/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScaledSurface
import Mathlib.Tactic.Ring

/-!
# Collecting the flux costs after absorption

§5. Only the two energy coefficients are enlarged.
Keep the position and smoothing costs separate so their constants
are fixed before choosing the smoothing tolerance.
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

theorem flux_collect {P B D₀ C G I L W Y X Z : ℝ≥0∞} :
    P * (D₀ * W) + P * (D₀ * W) +
        ((B * W + X + Z) + C * W) + (G * Y + I * (D₀ * W)) + L * (W+Y) ≤
      (P*D₀ + P*D₀ + B + C + G + I*D₀ + L) * (W+Y) + X + Z := by
  calc
    _ = (P*D₀ + P*D₀ + B + C + I*D₀)*W + G*Y + L*(W+Y) + X + Z := by ring
    _ ≤ (P*D₀ + P*D₀ + B + C + I*D₀)*(W+Y) + G*(W+Y) + L*(W+Y) + X + Z :=
      add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)) le_rfl) le_rfl) le_rfl
    _ = _ := by ring

end RemovableSingularityLean.IntrinsicFlux
