/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Lifting a comparison graph to the ambient space

§3. Compose the planar graph function with orthogonal projection.
The derivative and Hessian bounds are preserved because projection has
operator norm at most one in each argument.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Projecting a point of the base plane recovers its coordinates. -/
theorem comparison_left_inverse (i : Plane →ₗᵢ[ℝ] E3) (a : Plane) :
    i.toContinuousLinearMap.adjoint (i a) = a :=
  DFunLike.congr_fun i.adjoint_comp_self a

/-- Extending the height constantly in the normal direction preserves
C² regularity and both derivative bounds at points of the base plane. -/
theorem comparison_lift_bounds {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a : Plane}
    (hc : ContDiffAt ℝ 2 u a) :
    let L := i.toContinuousLinearMap.adjoint
    let v := fun z : E3 => u (L z)
    ContDiffAt ℝ 2 v (i a) ∧ ‖fderiv ℝ v (i a)‖ ≤ ‖fderiv ℝ u a‖ ∧
      ‖fderiv ℝ (fderiv ℝ v) (i a)‖ ≤ ‖fderiv ℝ (fderiv ℝ u) a‖ := by
  intro L v
  let T := (ContinuousLinearMap.compL ℝ E3 Plane ℝ).flip L
  have ha : L (i a) = a := comparison_left_inverse i a
  have hL : ‖L‖ ≤ 1 := by
    rw [show ‖L‖ = ‖i.toContinuousLinearMap‖ from ContinuousLinearMap.adjoint.norm_map _]
    exact i.norm_toContinuousLinearMap_le
  have hT : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun M => ?_
    rw [one_mul]
    exact (M.opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg M) hL)
  have hu : ContDiffAt ℝ 2 u (L (i a)) := ha.symm ▸ hc
  have hd : fderiv ℝ v =ᶠ[𝓝 (i a)] T ∘ (fderiv ℝ u ∘ L) := by
    filter_upwards [L.continuous.continuousAt.eventually (hu.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  refine ⟨hu.comp (i a) L.contDiff.contDiffAt, ?_, ?_⟩
  · rw [hd.eq_of_nhds, Function.comp_apply, Function.comp_apply, ha]
    exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  · have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hf := T.hasFDerivAt.comp (i a) (hdu.hasFDerivAt.comp (i a) L.hasFDerivAt)
    rw [hd.fderiv_eq, hf.fderiv, ha]
    refine (T.opNorm_comp_le _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg ((fderiv ℝ (fderiv ℝ u) a).comp L)) hT).trans ?_
    exact ((fderiv ℝ (fderiv ℝ u) a).opNorm_comp_le L).trans
      (mul_le_of_le_one_right (norm_nonneg _) hL)

end RemovableSingularityLean.RemovalCriteria
