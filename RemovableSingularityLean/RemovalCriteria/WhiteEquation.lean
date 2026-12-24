/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteEnergy
public import RemovableSingularityLean.RemovalCriteria.SlideGraph
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# Stationary graph equation on the disks of White's argument

§2 and §3. Pull the local defining function back to the
original surface, including one factor of the scale in its height.
The gradient is unchanged, and the divergence acquires exactly one
factor of the scale when we return to the normalized graph.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace LocalGeometry FiniteGenus MeasureTheory
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1

variable {S : Set E3} {F : E3 → E3 → ℝ} {D : E3 → ℝ}
    {p x n : E3} {ℓ l : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : Plane}
local notation "A" => (fun y : E3 => p + ℓ • y)
local notation "J" => (fun y : E3 => ℓ⁻¹ • (y - p))

private theorem white_div_scale (Y : E3 → E3) (p : E3) (ℓ : ℝ) (x : E3) :
    ambientDiv (fun y => Y (p + ℓ • y)) x = ℓ * ambientDiv Y (p + ℓ • x) := by
  have he : fderiv ℝ (fun y => Y (p + ℓ • y)) x = ℓ • fderiv ℝ Y (p + ℓ • x) := by
    change fderiv ℝ (fun y => (fun z => Y (p + z)) (ℓ • y)) x = _
    rw [fderiv_comp_smul (f := fun z => Y (p + z)) ℓ, fderiv_comp_add_left (f := Y) p]
  simp only [ambientDiv, he, smul_apply, real_inner_smul_right,
    Finset.mul_sum]

private theorem white_level_gradient (hℓ : 0 < ℓ) (D : E3 → ℝ) (y : E3) :
    gradient (ℓ • (D ∘ J)) (A y) = gradient D y := by
  apply (toDual ℝ E3).injective
  rw [toDual_gradient, toDual_gradient, fderiv_const_smul_field, Pi.smul_apply]
  change ℓ • fderiv ℝ (fun z => (fun w => D (ℓ⁻¹ • w)) (z - p)) (p + ℓ • y) = _
  rw [fderiv_comp_sub (f := fun w => D (ℓ⁻¹ • w)) p, add_sub_cancel_left,
    fderiv_comp_smul (f := D) ℓ⁻¹, inv_smul_smul₀ hℓ.ne',
    smul_inv_smul₀ hℓ.ne']

variable (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (B \ {0}))

include hl hb hh hf hs hstat

/-- A defining equation for the rescaled surface satisfies the graph
equation at its regular points for the very same rescaled integrand. -/
theorem white_graph_equation_at (hℓ : 0 < ℓ) (hx : A x ∈ S) (hx' : A x ∈ B)
    (hc : ContDiffAt ℝ 2 D x) (hreg : gradient D x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, A y ∈ S ↔ D y = 0) (w : E3) :
    graphEquationAt (fun y z => F (A y) z) D w x := by
  let f := ℓ • (D ∘ J)
  have hj : J (A x) = x := by simp [inv_smul_smul₀ hℓ.ne']
  have hj' : ContDiffAt ℝ 2 J (A x) :=
    (contDiffAt_id.sub contDiffAt_const).const_smul _
  have hc' : ContDiffAt ℝ 2 f (A x) := by
    have hcJ : ContDiffAt ℝ 2 D (J (A x)) := hj.symm ▸ hc
    exact (hcJ.comp (f := J) (A x) hj').const_smul ℓ
  have hS : ∀ᶠ y in 𝓝 (A x), y ∈ S ↔ f y = 0 := by
    have ht : Tendsto J (𝓝 (A x)) (𝓝 (J (A x))) := hj'.continuousAt.tendsto
    rw [hj] at ht
    filter_upwards [ht.eventually he] with y hy
    have hAJ : A (J y) = y := by simp [smul_inv_smul₀ hℓ.ne']
    change A (J y) ∈ S ↔ D (J y) = 0 at hy
    rw [hAJ] at hy
    simp only [f, Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right hℓ.ne', hy]
  have hreg' : gradient f (A x) ≠ 0 := by
    rw [show gradient f (A x) = gradient D x from white_level_gradient hℓ D x]
    exact hreg
  obtain ⟨m, φ, hφ⟩ := exists_normal_chart hs hx
  have hd := cahnHoffman_div_of_defining_function hl hb hh hf hs hstat hφ hx' hc' hreg' hS
  have hY : cahnHoffman (fun y z => F (A y) z) (gradient D) =
      fun y => cahnHoffman F (gradient f) (A y) := by
    funext y
    simp only [cahnHoffman, f, white_level_gradient hℓ]
  have ha : ContDiffAt ℝ 2 A x := contDiffAt_const.add (contDiffAt_id.const_smul _)
  have hhom : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F (A y) (t • z) = |t| * F (A y) z :=
    (ha.continuousAt.eventually (isOpen_ball.mem_nhds hx')).mono fun y hy => hh _ hy
  have hG : ContDiffAt ℝ 2 (Function.uncurry fun y z => F (A y) z) (x, gradient D x) :=
    (hf _ hx' _ hreg).comp (g := Function.uncurry F)
      (f := fun q : E3 × E3 => (A q.1, q.2)) (x, gradient D x)
      ((ha.comp (f := Prod.fst) (x, gradient D x) contDiffAt_fst).prodMk contDiffAt_snd)
  rw [graphEquationAt, graphFlux_div hhom hG hc (he.self_of_nhds.mp hx), hY,
    white_div_scale, hd, mul_zero, sub_zero]

local notation "Q" => i.toContinuousLinearMap.adjoint
local notation "φ" => (fun y : Plane => i y + u y • n)
local notation "d" => (fun z : E3 => ⟪n, z⟫ - u (Q z))

/-- The actual scalar graph solves the equation on its entire domain.
The local inverse only has to recover surface points near the chosen
sheet, so this also applies in a ball containing other sheets. -/
theorem white_scalar_equation (hℓ : 0 < ℓ) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u a) (hx : A (φ a) ∈ B)
    (hg : ∀ᶠ y in 𝓝 a, A (φ y) ∈ S) (hq : Q (φ a) = a)
    (hinv : ∀ᶠ z in 𝓝 (φ a), A z ∈ S → φ (Q z) = z) :
    graphEquationAt (fun y z => F (A y) z) d n (φ a) := by
  have he (z : E3) : φ (Q z) = z ↔ d z = 0 := by
    change i (Q z) + u (Q z) • n = z ↔ ⟪n, z⟫ - u (Q z) = 0
    rw [white_projection_split hn hi, sub_add, sub_eq_self, ← sub_smul,
      smul_eq_zero, or_iff_left (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))]
  have hQ : Q n = 0 := by
    apply i.injective
    rw [white_projection_split hn hi, real_inner_self_eq_norm_sq, hn, one_pow, one_smul,
      sub_self, map_zero]
  have ht : ∀ z : E3, ∀ t : ℝ, d (z + t • n) = d z + t := by
    intro z t
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, map_add, map_smul, hQ, smul_zero, add_zero, add_sub_right_comm]
  have hc : ContDiffAt ℝ 2 d (φ a) := by
    have hu' : ContDiffAt ℝ 2 u (Q (φ a)) := by rwa [hq]
    exact (contDiffAt_const.inner ℝ contDiffAt_id).sub
      (hu'.comp (f := Q) _ (Q).contDiff.contDiffAt)
  have hreg : gradient d (φ a) ≠ 0 := by
    have hv := leaf_axial_derivative ht (hc.differentiableAt (by norm_num))
    intro hz
    rw [← inner_gradient_left, hz, inner_zero_left] at hv
    exact zero_ne_one hv
  refine white_graph_equation_at hl hb hh hf hs hstat hℓ hg.self_of_nhds hx hc hreg ?_ n
  have htQ : Tendsto Q (𝓝 (φ a)) (𝓝 a) := by
    simpa only [hq] using (Q).continuous.tendsto (φ a)
  filter_upwards [hinv, htQ.eventually hg] with z hz hz'
  rw [← he z]
  exact ⟨hz, fun e => e ▸ hz'⟩

/-- Reduction of curvature decay to a planar interior estimate for the
rescaled graph equation. The estimate has no surface, properness, or
curvature data. In this application even the second derivatives are
already bounded uniformly before applying the estimate. -/
theorem white_decay_of_interior_estimate {R : ℝ} (hR : 0 < R)
    (hp : proper_in S (B \ {0}))
    (hint : IntegrableOn (fun x => gapBaseCurvature S x ^ 2)
      (S ∩ ball (0 : E3) R) (surfaceMeasure E3))
    (hest : ∀ s ∈ Ioc (0 : ℝ) (1 / 16), ∃ C : ℝ,
      ∀ (q : E3) (t : ℝ), ‖q‖ < 1 / 4 → 0 < t → t < 1 / 4 →
      ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
        let L := j.toContinuousLinearMap.adjoint
        let g := fun y => j y + v y • m
        let H := fun z : E3 => ⟪m, z⟫ - v (L z)
        ‖m‖ = 1 → (∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w) →
        v 0 = 0 → fderiv ℝ v 0 = 0 →
        (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧ ‖g y‖ ≤ 1 ∧
          (∀ b c : Plane, ‖b‖ = 1 → ‖c‖ = 1 → |fderiv ℝ (fderiv ℝ v) y b c| ≤ 54) ∧
          graphEquationAt (fun z w => F (q + t • z) w) H m (g y)) →
        ∀ y ∈ ball 0 (s / 2),
          ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) 0‖ ≤ C * Real.sqrt ‖y‖) :
    Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0) := by
  refine white_decay_of_graph_hessian hs hp one_pos hR hstat hint ?_
  intro c hc s
  have hs' : 0 < s := lt_min (div_pos hc.1 (by norm_num)) (by norm_num)
  obtain ⟨C, hC⟩ := hest s ⟨hs', min_le_right _ _⟩
  refine ⟨1 / 4, C, by norm_num, ?_⟩
  intro q t α T V W _ hq ht ht' hT _ _ hsub hk m j v L g hm hj hv hd hg
  refine hC q t hq ht ht' m j v hm hj hv hd ?_
  intro y hy
  obtain ⟨hu, hdu, hyW, he, hinv⟩ := hg y hy
  have hnear : ∀ᶠ z in 𝓝 y, g z ∈ T :=
    (show ∀ᶠ z in 𝓝 y, z ∈ ball (0 : Plane) s from isOpen_ball.mem_nhds hy).mono
      fun z hz => (hg z hz).2.2.1.1
  have hnorm : ‖g y‖ ≤ c := mem_closedBall_zero_iff.mp hyW.2
  refine ⟨hu, hdu, hnorm.trans hc.2, ?_, ?_⟩
  · intro b e hbe he'
    have h := white_hessian_le_curvature hT hm hj hu hdu hnear hbe he'
    exact h.trans ((mul_le_mul_of_nonneg_left (hk _ hyW) (by norm_num)).trans (by norm_num))
  · exact white_scalar_equation hl hb hh hf hs hstat ht hm hj hu (hsub hyW.2).1 hnear he hinv

end RemovableSingularityLean.RemovalCriteria
