/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapArea
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Positivity

/-!
# Measure properties of the induced area

The normalized planar Hausdorff measure is an additive Haar measure.
Weighting by the chart Jacobian gives the absolute continuity required for
the Lipschitz passage and finite mass on each compact regular patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

private theorem gap_plane_haar : (surfaceMeasure Plane).IsAddHaarMeasure := by
  have hh : (μH[2] : Measure Plane).IsAddHaarMeasure := by
    simpa using (isAddHaarMeasure_hausdorffMeasure (E := Plane))
  exact Measure.IsAddHaarMeasure.smul _
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

/-- This supplies the chart measure condition used with Lipschitz tests. -/
theorem gapParamArea_ac (X : Plane → Space) (s : Set Plane) :
    (gapParamArea X).restrict s ≪ (volume : Measure Plane) := by
  let _ := gap_plane_haar
  exact Measure.restrict_le_self.absolutelyContinuous.trans
    ((withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_isAddHaarMeasure (surfaceMeasure Plane) volume))

/-- The area of a compact parametrized patch is finite. -/
theorem gapParamArea_lt_top {X : Plane → Space} {k : Set Plane}
    (hk : IsCompact k) (hX : ∀ x ∈ k, ContDiffAt ℝ 1 X x) :
    gapParamArea X k < ∞ := by
  let _ := gap_plane_haar
  have hc : ContinuousOn (gapJac X) k :=
    fun x hx => (continuousAt_gap_normDet (hX x hx)).continuousWithinAt
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hc
  rw [gapParamArea, withDensity_apply _ hk.measurableSet]
  have hle : (∫⁻ x in k, ENNReal.ofReal (gapJac X x) ∂surfaceMeasure Plane) ≤
      ∫⁻ _ in k, ENNReal.ofReal B ∂surfaceMeasure Plane := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hB x hx))
  rw [setLIntegral_const] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top)

/-- Integrability for the parameter measure is equivalent to integrability
of the Jacobian-weighted function on the normalized plane. -/
theorem integrableOn_gapParamArea_iff {X : Plane → Space} {k : Set Plane}
    (hk : MeasurableSet k) (hX : ∀ x ∈ k, ContDiffAt ℝ 1 X x) (g : Plane → ℝ) :
    IntegrableOn g k (gapParamArea X) ↔
      IntegrableOn (fun x => gapJac X x * g x) k (surfaceMeasure Plane) := by
  have hc : ContinuousOn (gapJac X) k :=
    fun x hx => (continuousAt_gap_normDet (hX x hx)).continuousWithinAt
  have hm := (continuous_real_toNNReal.comp_continuousOn hc).aemeasurable
    (μ := surfaceMeasure Plane) hk
  unfold IntegrableOn gapParamArea
  rw [restrict_withDensity hk]
  simpa only [Function.comp_apply, ENNReal.ofReal, NNReal.smul_def, Real.coe_toNNReal _ (gapJac_nonneg _ _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul₀ hm (g := g))

end RemovableSingularityLean.LocalGeometry
