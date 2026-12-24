/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Compactness of the orthonormal frames for comparison disks

§3. Keep the unit normal and the isometric embedding of the
coordinate plane together. Norm preservation and orthogonality are
closed conditions for each vector of the plane.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric Set
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => (Plane →L[ℝ] E3)

/-- The parameter set of all normal directions and orthonormal frames
of their perpendicular planes is compact. -/
theorem comparison_frames :
    IsCompact {q : E3 × Frame | ‖q.1‖ = 1 ∧ ∃ i : Plane →ₗᵢ[ℝ] E3,
      q.2 = i.toContinuousLinearMap ∧ ∀ y, ⟪q.1, i y⟫ = 0} := by
  refine ((isCompact_sphere (0 : E3) 1).prod
    (isCompact_closedBall (0 : Frame) 1)).of_isClosed_subset ?_ ?_
  · let A := fun y : Plane => {q : E3 × Frame | ‖q.2 y‖ = ‖y‖} ∩
      {q : E3 × Frame | ⟪q.1, q.2 y⟫ = 0}
    have hA (y : Plane) : IsClosed (A y) := by
      have he : Continuous (fun q : E3 × Frame => q.2 y) :=
        continuous_snd.clm_apply continuous_const
      exact (isClosed_eq he.norm continuous_const).inter
        (isClosed_eq (continuous_fst.inner he) continuous_const)
    have he : {q : E3 × Frame | ‖q.1‖ = 1 ∧ ∃ i : Plane →ₗᵢ[ℝ] E3,
        q.2 = i.toContinuousLinearMap ∧ ∀ y, ⟪q.1, i y⟫ = 0} =
        {q : E3 × Frame | ‖q.1‖ = 1} ∩ ⋂ y, A y := by
      ext q
      constructor
      · rintro ⟨hn, i, hi, ho⟩
        refine ⟨hn, mem_iInter.mpr fun y => ?_⟩
        change ‖q.2 y‖ = ‖y‖ ∧ ⟪q.1, q.2 y⟫ = 0
        rw [hi]
        exact ⟨i.norm_map y, ho y⟩
      · rintro ⟨hn, hq⟩
        let i : Plane →ₗᵢ[ℝ] E3 := ⟨q.2.toLinearMap, fun y => (mem_iInter.mp hq y).1⟩
        exact ⟨hn, i, rfl, fun y => (mem_iInter.mp hq y).2⟩
    rw [he]
    exact (isClosed_eq continuous_fst.norm continuous_const).inter (isClosed_iInter hA)
  · rintro q ⟨hn, i, hi, _⟩
    refine ⟨mem_sphere_zero_iff_norm.mpr hn, mem_closedBall_zero_iff.mpr ?_⟩
    rw [hi]
    exact i.norm_toContinuousLinearMap_le

end RemovableSingularityLean.RemovalCriteria
