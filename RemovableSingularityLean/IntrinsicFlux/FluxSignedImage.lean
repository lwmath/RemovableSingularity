/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellMeasure
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Measurability of a signed density from its polar expression

§5. Extend a measurable representative
from the injective parameters before the cut. Its exceptional set
has area-null image by differentiability of the position map.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_signed_image {I : Set Q} {X : Q → E3} {w : E3 → ℝ}
    (hi : IsSigmaCompact I) (hd : ∀ q ∈ I, DifferentiableAt ℝ X q)
    (hin : InjOn X (massBeforeCut I)) (hw : AEMeasurable (w ∘ X) (volume.restrict I)) :
    AEMeasurable w ((surfaceMeasure E3).restrict (X '' I)) := by
  let J := massBeforeCut I
  have hm : MeasurableSet J := by
    obtain ⟨K,hK,he⟩ := (mass_before_cut hi).1
    unfold J
    exact he ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hI : MeasurableSet I := by
    obtain ⟨K,hK,he⟩ := hi
    rw [← he]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hc : ContinuousOn X I := fun q hq => (hd q hq).continuousAt.continuousWithinAt
  have hX : MeasurableSet (X '' I) := by
    obtain ⟨K,hK,he⟩ := hi.image_of_continuousOn hc
    rw [← he]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hemb := (hc.mono (show J ⊆ I from fun _ h => h.1)).measurableEmbedding hm hin
  obtain ⟨g,hg,hg'⟩ := hemb.exists_measurable_extend
    (hw.measurable_mk.comp measurable_subtype_coe) (fun _ => ⟨0⟩)
  let A := {q ∈ I | g (X q) ≠ w (X q)}
  have ha : volume A = 0 := by
    have hh : ∀ᵐ q ∂(volume : Measure Q), q ∉ A := by
      filter_upwards [(ae_restrict_iff' hI).mp hw.ae_eq_mk,
        show ∀ᵐ q ∂(volume : Measure Q), q ∉ I \ J by
          simpa only [ae_iff,not_not,ofPred_mem_eq] using (mass_before_cut hi).2] with q hq hj h
      have hqJ : q ∈ J := by_contra fun hn => hj ⟨h.1,hn⟩
      exact h.2 ((congrFun hg' (⟨q,hqJ⟩ : J)).trans (hq h.1).symm)
    simpa only [ae_iff,not_not, ofPred_mem_eq] using hh
  let _ : (μH[2] : Measure Q).IsAddHaarMeasure := by
    simpa [Module.finrank_prod] using (isAddHaarMeasure_hausdorffMeasure (E := Q))
  let _ : (volume : Measure Q).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hzero : μH[2] A = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (μH[2] : Measure Q) volume ha
  have hd' : DifferentiableOn ℝ X A := fun _ h => (hd _ h.1).differentiableWithinAt
  have hn : surfaceMeasure E3 (X '' A) = 0 := by
    rw [surfaceMeasure,smul_apply,hd'.hausdorffMeasure_image_eq_zero zero_le_two hzero,smul_zero]
  refine hg.aemeasurable.congr ((ae_restrict_iff' hX).mpr ?_)
  filter_upwards [show ∀ᵐ x ∂surfaceMeasure E3, x ∉ X '' A by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using hn] with y hy h
  obtain ⟨q,hq,rfl⟩ := h
  exact by_contra fun h => hy ⟨q,⟨hq,h⟩,rfl⟩

end RemovableSingularityLean.IntrinsicFlux
