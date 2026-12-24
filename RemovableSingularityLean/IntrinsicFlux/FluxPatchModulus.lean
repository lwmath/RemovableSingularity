/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBJet
import RemovableSingularityLean.LocalGeometry.GBWeakGraph
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform interior modulus on a normalized tangent graph

§5. The Hessian bound and the horizontal tangent at the
origin keep the unnormalized normal in the coefficient annulus.
The interior constant depends only on the ellipticity and coefficient
bounds, so the center and scale can vary with the graph.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : E3) 1
local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))
local notation "s" => (1 / 2048 : ℝ)

private theorem flux_patch_equation {F : E3 → E3 → ℝ}
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    {m q : E3} {t : ℝ} {j : Plane →ₗᵢ[ℝ] E3} {v : Plane → ℝ} {y : Plane}
    (hm : ‖m‖ = 1) (hj : ∀ w, ⟪m,w⟫ = 0 ↔ ∃ z, j z = w) (hc : ContDiffAt ℝ 2 v y) :
    let L := j.toContinuousLinearMap.adjoint
    let g := fun a => j a + v a • m
    let H := fun z : E3 => ⟪m,z⟫ - v (L z)
    let N := m - j (gradient v y)
    let P := fderiv ℝ (fderiv ℝ (F (q + t • g y))) N
    ‖q + t • g y‖ ≤ 1/2 →
    graphEquationAt (fun z w => F (q + t • z) w) H m (g y) →
    (∑ a, ∑ b, P (j (e a)) (j (e b)) * fderiv ℝ (fderiv ℝ v) y (e a) (e b)) =
      t * mixedNormalTrace F (q + t • g y) N := by
  intro L g H N P hpos hgraph
  let α := fun z : E3 => q + t • z
  have hx : α (g y) ∈ B := mem_ball_zero_iff.mpr (hpos.trans_lt (by norm_num))
  have hα : ContDiffAt ℝ 2 α (g y) := contDiffAt_const.add (contDiffAt_id.const_smul _)
  have hhom : ∀ᶠ z in 𝓝 (g y), ∀ (w : E3) (r : ℝ), F (α z) (r • w) = |r| * F (α z) w :=
    (hα.continuousAt.eventually (isOpen_ball.mem_nhds hx)).mono fun _ hz => hh _ hz
  have hG (w : E3) (hw : w ≠ 0) :
      ContDiffAt ℝ 2 (Function.uncurry fun z b => F (α z) b) (g y,w) :=
    ((hf _ hx w hw).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).comp
      (g := Function.uncurry F) (f := fun z : E3 × E3 => (α z.1,z.2)) (g y,w)
      ((hα.comp (f := Prod.fst) (g y,w) contDiffAt_fst).prodMk contDiffAt_snd)
  refine (white_planar_equation (G := fun z b => F (α z) b) hm hj hc hhom hG hgraph).trans ?_
  change mixedNormalTrace (fun z w => F (q + t • z) w) (g y) N = _
  rw [mixedNormalTrace_dilate (fun z => F (q + z)) t (g y) N]
  unfold mixedNormalTrace
  simp only [fderiv_comp_add_left (f := fun z => gradient (F z) N)]

theorem flux_patch_modulus {l M : ℝ} (hl : 0 < l) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ z ∈ W, ‖fderiv ℝ (fderiv ℝ (F z.1)) z.2‖ ≤ M ∧ |mixedNormalTrace F z.1 z.2| ≤ M) →
      (∀ z ∈ W, ∀ w ∈ W,
        ‖fderiv ℝ (fderiv ℝ (F z.1)) z.2 - fderiv ℝ (fderiv ℝ (F w.1)) w.2‖ ≤ M * dist z w ∧
        |mixedNormalTrace F z.1 z.2 - mixedNormalTrace F w.1 w.2| ≤ M * dist z w) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
      ∀ (q : E3) (t : ℝ), ‖q‖ < 1 / 4 → 0 < t → t < 1 / 4 →
      ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
        let L := j.toContinuousLinearMap.adjoint
        let g := fun y => j y + v y • m
        let H := fun z : E3 => ⟪m,z⟫ - v (L z)
        ‖m‖ = 1 → (∀ w, ⟪m,w⟫ = 0 ↔ ∃ z, j z = w) →
        v 0 = 0 → fderiv ℝ v 0 = 0 →
        (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
          (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) ∧
          graphEquationAt (fun z w => F (q + t • z) w) H m (g y)) →
        ∀ y ∈ ball 0 (s / 2),
          ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) 0‖ ≤ C * Real.sqrt ‖y‖ := by
  have hs : 0 < s := by norm_num
  have hM' := zero_lt_one.trans_le hM
  obtain ⟨C,hC,hlin⟩ := graphbound_linear_interior (p := 2) (γ := 1/2)
    (half_pos hs) (half_lt_self hs) (show 0 < l/48 by positivity)
    (show 0 < M * (3+54) by positivity) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro F hh hf hsize hlip hell q t hq ht ht' m j v L g H hm hj _ hd₀ hg
  have hc : ∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y := fun y hy => (hg y hy).1
  have hess : ∀ y ∈ ball 0 s, ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ 54 := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun b hb => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun c hbc => ?_
    rw [Real.norm_eq_abs]
    exact (hg y hy).2.2.2.1 b c hb hbc
  have hd : ∀ y ∈ ball 0 s, ‖fderiv ℝ v y‖ ≤ 4/3 := by
    intro y hy
    have h := (convex_ball (0 : Plane) s).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hc z hz).fderiv_right (m := 1) (by decide)).differentiableAt
        one_ne_zero) hess (mem_ball_self hs) hy
    rw [hd₀,sub_zero,sub_zero] at h
    linarith only [h,mem_ball_zero_iff.mp hy]
  have hpos : ∀ y ∈ ball 0 s, ‖q + t • g y‖ ≤ 1/2 := by
    intro y hy
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    linarith only [hq,ht',mul_le_of_le_one_right ht.le (hg y hy).2.2.1]
  obtain ⟨_,hK,hcoef⟩ := graphbound_coefficients hl (show (0:ℝ) ≤ 54 by norm_num)
    hM hh hf hsize hlip hell
  obtain ⟨ha,he,hA,_,hF⟩ := hcoef q m t s j v ht (by linarith only [ht']) hm
    (fun z => (hj _).mpr ⟨z,rfl⟩) hc hd hess hpos
  have hsol := (hlin _ _ v hc (fun z hz => (hess z hz).trans hK) ha he hA hF
    (fun z hz => flux_patch_equation hh hf hm hj (hc z hz) (hpos z hz) (hg z hz).2.2.2.2)).1
  intro y hy
  rw [Real.sqrt_eq_rpow,← dist_zero_right y]
  exact hsol y hy 0 (mem_ball_self (half_pos hs))

end RemovableSingularityLean.IntrinsicFlux
