/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassArea
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Restriction of polar area to one cell

§4. Removing an area-null set from the cell does not
change either integral. Outside the cell no coverage is required.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

theorem mass_area_cell {P : ℝ × ℝ → E3} {J : Set (ℝ × ℝ)} {j : ℝ × ℝ → ℝ}
    {M : Set E3} (hM : MeasurableSet M) (hcov : surfaceMeasure E3 (M \ P '' J) = 0)
    (ho : IsSigmaCompact J) (hi : InjOn P J) (hc : ∀ q ∈ J, ContDiffAt ℝ 1 P q)
    (hj : ∀ q ∈ J, 0 < j q)
    (hg : ∀ q ∈ J, let L := fderiv ℝ P q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
        ⟪L (0,1), L (0,1)⟫ = j q ^ 2)
    (hD : MeasurableSet (J ∩ P ⁻¹' M))
    (g : E3 → ℝ≥0∞) :
    (∫⁻ y in M, g y ∂surfaceMeasure E3) =
      ENNReal.ofReal svAreaFactor * ∫⁻ q in J ∩ P ⁻¹' M, g (P q) * ENNReal.ofReal (j q) := by
  have hJ : MeasurableSet J := by
    obtain ⟨K,hK,hKs⟩ := ho
    rw [← hKs]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have he : M =ᵐ[surfaceMeasure E3] M ∩ P '' J := by
    apply ae_eq_set.mpr
    constructor
    · have hsub : M \ (M ∩ P '' J) ⊆ M \ P '' J :=
        fun _ hx => ⟨hx.1,fun h => hx.2 ⟨hx.1,h⟩⟩
      exact measure_mono_null hsub hcov
    · rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]
  rw [Measure.restrict_congr_set he, ← Measure.restrict_restrict hM,
    ← lintegral_indicator hM, mass_area ho hi hc hj hg,
    ← lintegral_indicator hD, ← lintegral_indicator hJ]
  congr 1
  apply lintegral_congr
  intro q
  by_cases h : q ∈ J
  · by_cases hm : P q ∈ M <;> simp [h,hm]
  · simp [h]

end RemovableSingularityLean.OneSidedCurvature
