/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaBase
public import RemovableSingularityLean.LocalGeometry.JOBase
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import RemovableSingularityLean.LocalGeometry.LogGapImage
import Mathlib.Tactic.Positivity

/-!
# Transfer of the normal variation to the parameter plane

§2. Convert surface integrals on open patches to the
Lebesgue measure used by coordinate integration by parts. The
positive normalization constant is independent of the patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

/-- The project normalization preserves the Haar property in dimension two. -/
theorem sv_plane_haar : (surfaceMeasure Plane).IsAddHaarMeasure := by
  have hh : (μH[2] : Measure Plane).IsAddHaarMeasure := by
    simpa using (isAddHaarMeasure_hausdorffMeasure (E := Plane))
  exact Measure.IsAddHaarMeasure.smul _
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

attribute [local instance] sv_plane_haar

/-- Conversion factor from planar volume to the project measure. -/
@[expose] noncomputable def svAreaFactor : ℝ :=
  Measure.addHaarScalarFactor (surfaceMeasure Plane) volume

theorem svAreaFactor_pos : 0 < svAreaFactor :=
  NNReal.coe_pos.mpr
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (surfaceMeasure Plane) volume)

/-- The chart formula on an arbitrary open subset. -/
theorem sv_area_open {X : Plane → E3} {s : Set Plane} (hs : IsOpen s)
    (hc : ∀ x ∈ s, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ s, Function.Injective (D X x)) (hin : InjOn X s)
    {d : E3 → ℝ} (hd : IntegrableOn d (X '' s) (surfaceMeasure E3)) :
    IntegrableOn (fun x => joArea X x * d (X x)) s ∧
    (∫ y in X '' s, d y ∂surfaceMeasure E3) =
      svAreaFactor * ∫ x in s, joArea X x * d (X x) := by
  have hX : ContDiffOn ℝ 2 X s := fun x hx => (hc x hx).contDiffWithinAt
  have h1 : ∀ x ∈ s, ContDiffAt ℝ 1 X x := fun x hx => (hc x hx).of_le (by decide)
  have he := Measure.isAddLeftInvariant_eq_smul (surfaceMeasure Plane) volume
  constructor
  · have h := (integrableOn_gapParamArea_iff hs.measurableSet h1 _).mp
      ((integrableOn_gap_image_iff hs hin hX hi d).mp hd)
    rw [IntegrableOn, he, Measure.restrict_smul] at h
    exact (integrable_smul_measure
      (ENNReal.coe_ne_zero.mpr
        (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (surfaceMeasure Plane) volume).ne')
      ENNReal.coe_ne_top).mp h
  · rw [integral_gap_image hs hin hX hi d, integral_gapParamArea hs.measurableSet h1,
      he, Measure.restrict_smul, integral_smul_nnreal_measure]
    rfl

/-- Surface integrals over the open disk of a regular patch. -/
theorem sv_area {X : Plane → E3} {r : ℝ}
    (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ closedBall 0 r, Function.Injective (D X x)) (hin : InjOn X (closedBall 0 r))
    {d : E3 → ℝ} (hd : IntegrableOn d (X '' ball 0 r) (surfaceMeasure E3)) :
    IntegrableOn (fun x => joArea X x * d (X x)) (ball 0 r) ∧
    (∫ y in X '' ball 0 r, d y ∂surfaceMeasure E3) =
      svAreaFactor * ∫ x in ball 0 r, joArea X x * d (X x) :=
  sv_area_open isOpen_ball (fun x hx => hc x (ball_subset_closedBall hx))
    (fun x hx => hi x (ball_subset_closedBall hx)) (hin.mono ball_subset_closedBall) hd

end RemovableSingularityLean.LocalGeometry
