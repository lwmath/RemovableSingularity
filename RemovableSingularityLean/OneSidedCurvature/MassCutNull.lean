/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassBeforeCut
public import RemovableSingularityLean.Foundations.Variation
public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Surface area lost at final parameters and the angular seam

§2 and §4. A family reaching each cell point suffices for
coverage. Neither injectivity nor regularity of the cut time is needed
to discard the center, one angular seam and the last minimizing radii.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory

local notation "Q" => ℝ × ℝ

theorem mass_cut_null {D L : Set Q} {M : Set E3} {P : Q → E3} {z : E3} {a : ℝ}
    (hD : IsSigmaCompact D) (hL : ∀ q ∈ L, q.2 = a)
    (hd : ∀ q ∈ D ∪ L, DifferentiableAt ℝ P q)
    (hcov : M ⊆ insert z (P '' (D ∪ L))) :
    surfaceMeasure E3 (M \ P '' massBeforeCut D) = 0 := by
  let A := (D \ massBeforeCut D) ∪ L
  have hl : volume L = 0 := by
    refine measure_mono_null (t := (univ : Set ℝ) ×ˢ ({a} : Set ℝ))
      (fun q hq => ⟨mem_univ _,hL q hq⟩) ?_
    rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]
  have ha : volume A = 0 := measure_union_null (mass_before_cut hD).2 hl
  let _ : (μH[2] : Measure Q).IsAddHaarMeasure := by
    simpa [Module.finrank_prod] using (isAddHaarMeasure_hausdorffMeasure (E := Q))
  let _ : (volume : Measure Q).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hm : μH[2] A = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (μH[2] : Measure Q) volume ha
  have hd' : DifferentiableOn ℝ P A := fun _ h =>
    (hd _ (h.imp_left fun hx => hx.1)).differentiableWithinAt
  have hp : surfaceMeasure E3 (P '' A) = 0 := by
    rw [surfaceMeasure,smul_apply,hd'.hausdorffMeasure_image_eq_zero zero_le_two hm,smul_zero]
  have hz : surfaceMeasure E3 {z} = 0 := by
    let _ := Measure.nullSingletonClass_hausdorff E3 (zero_lt_two : (0 : ℝ) < 2)
    rw [surfaceMeasure,smul_apply,measure_singleton,smul_zero]
  refine measure_mono_null ?_ (measure_union_null hz hp)
  intro x hx
  rcases hcov hx.1 with h | ⟨q,hq,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨q,hq.imp_left fun hu => ⟨hu,fun h => hx.2 ⟨q,h,rfl⟩⟩,rfl⟩

end RemovableSingularityLean.OneSidedCurvature
