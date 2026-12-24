/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarSurface
public import RemovableSingularityLean.LocalGeometry.PolarRegular
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Surface area on a graph polar patch

§2. Lift the base chart to the graph in an orthonormal frame of
three-space. Compute the metric of this parametrization from the ray
equations and integrate its area in the project's surface measure.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

private noncomputable def polarPair : Plane ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

variable {i : Plane →ₗᵢ[ℝ] Space} {n : Space} {u : Plane → ℝ}

private theorem polar_lift_injective (hi : ∀ v, ⟪n, i v⟫ = 0) :
    Function.Injective (fun x => i x + u x • n) := by
  intro x y he
  refine ext_inner_right ℝ fun v => ?_
  have h := congrArg (fun z => ⟪z, i v⟫) he
  simpa only [inner_add_left, i.inner_map_map, real_inner_smul_left, hi, mul_zero,
    add_zero] using h

private theorem inner_polar_lift_fderiv {x : Plane} (hn : ‖n‖ = 1)
    (hi : ∀ v, ⟪n, i v⟫ = 0) (hu : DifferentiableAt ℝ u x) (v w : Plane) :
    let L := fderiv ℝ (fun y => i y + u y • n) x
    ⟪L v, L w⟫ = graphMetric (fderiv ℝ u x) v w := by
  have hd : HasFDerivAt (fun y => i y + u y • n)
      (i.toContinuousLinearMap + (fderiv ℝ u x).smulRight n) x :=
    i.toContinuousLinearMap.hasFDerivAt.fun_add (hu.hasFDerivAt.smul_const n)
  dsimp only
  rw [hd.fderiv]
  change ⟪i v + fderiv ℝ u x v • n, i w + fderiv ℝ u x w • n⟫ = _
  rw [inner_add_left, inner_add_right, inner_add_right, i.inner_map_map, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm n (i v),
    hi, hi, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, mul_zero, mul_zero,
    add_zero, zero_add, graphMetric]

variable {F W : ℝ × ℝ → Plane} {J : ℝ × ℝ → ℝ} {D : Set Plane}

/-- Area on an injective patch with positive angular factor. The first coordinate is
arclength and the second is angle. Only the rays meeting the patch are needed. -/
theorem surfaceMeasure_graph_polar (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hD : IsCompact D) (hinj : InjOn F ((fun q : Plane => (q 0, q 1)) '' D))
    (hf : ∀ q ∈ D, ContDiffAt ℝ 1 F (q 0, q 1))
    (hu : ∀ q ∈ D, ContDiffAt ℝ 1 u (F (q 0, q 1)))
    (hr : ∀ q ∈ D, ∃ (I : Set ℝ) (d : ℝ → ℝ) (N : ℝ → Plane), q 0 ∈ I ∧
      IsGraphPolarRay u F W (q 1) I (fun s => J (s, q 1)) d N)
    (hj : ∀ q ∈ D, 0 < J (q 0, q 1)) :
    surfaceMeasure Space ((fun q : Plane => i (F (q 0, q 1)) + u (F (q 0, q 1)) • n) '' D) =
      ∫⁻ q in D, ENNReal.ofReal (J (q 0, q 1)) ∂surfaceMeasure Plane := by
  let Y := fun x => i x + u x • n
  let X := Y ∘ F ∘ polarPair
  have hY (q : Plane) (hq : q ∈ D) : ContDiffAt ℝ 1 Y (F (polarPair q)) :=
    i.contDiff.contDiffAt.add ((hu q hq).smul contDiffAt_const)
  have hX (q : Plane) (hq : q ∈ D) : ContDiffAt ℝ 1 X q :=
    (hY q hq).comp q ((hf q hq).comp q polarPair.contDiff.contDiffAt)
  have he : InjOn X D :=
    (polar_lift_injective (u := u) hi).comp_injOn
      (hinj.comp polarPair.injective.injOn (mapsTo_image _ _))
  refine surfaceMeasure_polar_image (X := X) hD he hX hj ?_
  intro q hq
  have hd : DifferentiableAt ℝ F (polarPair q) := (hf q hq).differentiableAt one_ne_zero
  obtain ⟨I, d, N, ht, h⟩ := hr q hq
  have hm := h.metric ht hd
  have hinner (x y : Plane) :
      ⟪fderiv ℝ X q x, fderiv ℝ X q y⟫ =
        x 0 * y 0 + J (q 0, q 1) ^ 2 * x 1 * y 1 := by
    have hc := ((hY q hq).differentiableAt one_ne_zero).hasFDerivAt.comp q
      (hd.hasFDerivAt.comp q polarPair.hasFDerivAt)
    unfold X
    rw [hc.fderiv]
    exact (inner_polar_lift_fderiv hn hi ((hu q hq).differentiableAt one_ne_zero)
      (fderiv ℝ F (polarPair q) (polarPair x)) (fderiv ℝ F (polarPair q) (polarPair y))).trans
        (hm (polarPair x) (polarPair y))
  simp only [hinner, EuclideanSpace.basisFun_apply, PiLp.single_apply, ite_true, ite_false,
    zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero, zero_add, and_self]

/-- Before the first conjugate point, regularity along each positive subsegment
gives the sign of the Jacobi solution in the surface area formula. -/
theorem surfaceMeasure_graph_polar_before_singular (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hD : IsCompact D) (hinj : InjOn F ((fun q : Plane => (q 0, q 1)) '' D))
    (hf : ∀ q ∈ D, ContDiffAt ℝ 1 F (q 0, q 1))
    (hu : ∀ q ∈ D, ContDiffAt ℝ 1 u (F (q 0, q 1)))
    (hr : ∀ q ∈ D, 0 < q 0 ∧ ∃ (I : Set ℝ) (d : ℝ → ℝ) (N : ℝ → Plane),
      Icc 0 (q 0) ⊆ I ∧ IsGraphPolarRay u F W (q 1) I (fun s => J (s, q 1)) d N)
    (hreg : ∀ q ∈ D, ∀ s ∈ Ioc 0 (q 0), DifferentiableAt ℝ F (s, q 1) ∧
      Function.Injective (fderiv ℝ F (s, q 1))) :
    surfaceMeasure Space ((fun q : Plane => i (F (q 0, q 1)) + u (F (q 0, q 1)) • n) '' D) =
      ∫⁻ q in D, ENNReal.ofReal (J (q 0, q 1)) ∂surfaceMeasure Plane := by
  refine surfaceMeasure_graph_polar (W := W) (J := J) hn hi hD hinj hf hu ?_ ?_
  · intro q hq
    obtain ⟨ht, I, d, N, hs, h⟩ := hr q hq
    exact ⟨I, d, N, hs (right_mem_Icc.mpr ht.le), h⟩
  · intro q hq
    obtain ⟨ht, I, d, N, hs, h⟩ := hr q hq
    exact (h.density_before_singular ht hs (fun s h' => (hreg q hq s h').1)
      (fun s h' => (hreg q hq s h').2)).1

end RemovableSingularityLean.LocalGeometry
