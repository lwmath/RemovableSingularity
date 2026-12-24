/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffTrace
public import RemovableSingularityLean.LocalGeometry.SVDiv
import RemovableSingularityLean.LocalGeometry.SVWeightedIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Weak divergence form of the translation source

§4. Test the chart divergence with the spatial derivative
of the vertical differential. Its normal component gives the mean
curvature correction. Only second derivatives remain outside joR.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "ρ" => joArea X

open MeasureTheory
variable {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3} {r : ℝ}
local notation "Disk" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

@[expose] noncomputable def tubeAffLower (F : E3 → E3 → ℝ) (a : E3)
    (z : E3 × E3) (A : E3 →L[ℝ] E3) (f : Fin 2 → E3) : ℝ :=
  D (Function.uncurry F) z (a,0) * (∑ i, ⟪f i,A (f i)⟫) +
    D (D (Function.uncurry F)) z (a,0) (z.2,0)

theorem tube_aff_source
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ Disk, ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hshape : ∀ x ∈ Disk, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0)
    (a : E3) (hw : ContDiff ℝ 1 u) (hk : HasCompactSupport u) (htw : tsupport u ⊆ Disk) :
    let R := fun x => ρ x * (tubeAffC F a (Z x) (svGrad X u x) -
      u x * (joR F (Z x) (f x) (fun i => A x (f x i)) a + tubeAffLower F a (Z x) (A x) (f x)))
    IntegrableOn R Disk ∧ (∫ x in Disk, R x) = 0 := by
  intro R
  let B := tubeAffC F a ∘ Z
  let G := svWeight X u B
  let V := fun (_ _ : Fin 2) (_ : Plane) => (0 : E3 →L[ℝ] ℝ)
  have ht' x hx i := ht x hx (b i)
  have hB (x) (hx : x ∈ K) : ContDiffAt ℝ 1 B x :=
    (tube_aff_smooth (hg x hx) a).comp x (((hc x hx).of_le (by decide)).prodMk (hN x hx))
  refine sv_weighted_divergence (V := V) (G := G) ?_ ?_ hN ?_
  · intro j i
    have hv : tsupport (V j i) ⊆ tsupport u := closure_mono fun x hx _ => hx rfl
    exact ⟨fun _ _ => contDiffAt_const, hk.of_isClosed_subset (isClosed_tsupport _) hv, hv.trans htw⟩
  · intro j
    have hv : tsupport (G j) ⊆ tsupport u := by
      refine closure_mono fun x hx h => hx ?_
      simp [G,svWeight,h]
    exact ⟨fun x hx => sv_weight_smooth (hc x hx) (hi x hx) (ht' x hx)
      hw.contDiffAt (hB x hx) j, hk.of_isClosed_subset (isClosed_tsupport _) hv,hv.trans htw⟩
  intro x hx
  obtain ⟨hT, -, -, hf, htf, -⟩ := hshape x hx
  have h := ball_subset_closedBall hx
  have hd := isOpen_ball.eventually_mem hx
  simp only [V, fderiv_fun_const, Pi.zero_apply, zero_apply,
    sub_self, Finset.sum_const_zero, add_zero]
  let dB := (D (tubeAffC F a) (Z x)).comp ((ContinuousLinearMap.id ℝ E3).prod (A x))
  have hdB (i) : dB (D X x (b i)) = D B x (b i) := by
    have he := ((tube_aff_smooth (hg x h) a).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (((hc x h).differentiableAt (by decide)).hasFDerivAt.prodMk
        ((hN x h).differentiableAt one_ne_zero).hasFDerivAt)
    unfold B
    rw [he.fderiv]
    simp only [dB,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply,hT]
  refine Eq.trans (sv_div_point (hc x h) (hd.mono fun y hy => hi y (ball_subset_closedBall hy))
    (hN x h) (hn x h) (hd.mono fun y hy => ht' y (ball_subset_closedBall hy))
    hT hf htf hw.contDiffAt (hB x h) hdB) ?_
  have htr : (∑ i, dB (f x i) (f x i)) =
      -joR F (Z x) (f x) (fun i => A x (f x i)) a -
        D (D (Function.uncurry F)) (Z x) (a,0) (N x,0) :=
    tube_aff_trace (hg x h) (hh x hx) (hn x h) hf htf _ a
  have hnB : B x (N x) = D (Function.uncurry F) (Z x) (a,0) :=
    tube_aff_euler_dx (hg x h) (hh x hx) a
  rw [htr,hnB]
  unfold R tubeAffLower
  simp only [B, Function.comp_apply]
  ring

end RemovableSingularityLean.OneSidedCurvature
