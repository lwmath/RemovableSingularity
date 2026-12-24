/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftCS
public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Square of the average along a turn

§5. The normalized time measure has mass one.
Use a separate integral bound at each time, so no common exceptional
set of initial positions is required.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_turn_mean_square {μ : Measure E3} [SigmaFinite μ]
    {W : E3 → ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hm : AEMeasurable (Function.uncurry W) (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))))
    (hu : ∀ x, Measurable (W x))
    (hC : ∀ u ∈ Ioc (0 : ℝ) 1, (∫⁻ x, (W x u)^2 ∂μ) ≤ C) :
    AEMeasurable (fun x => ∫⁻ u in Ioc (0 : ℝ) 1, W x u) μ ∧
    (∫⁻ x, (∫⁻ u in Ioc (0 : ℝ) 1, W x u)^2 ∂μ) ≤ C := by
  refine ⟨hm.lintegral_prod_right',?_⟩
  have he := lintegral_lintegral_swap (f := fun x u => (W x u)^2) (hm.pow_const 2)
  refine (lintegral_mono (fun x => flux_shift_cs (hu x).aemeasurable)).trans ?_
  rw [he]
  refine (setLIntegral_mono' measurableSet_Ioc hC).trans ?_
  rw [setLIntegral_const,Real.volume_Ioc]
  simp

end RemovableSingularityLean.IntrinsicFlux
