/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Second moment of the curvature weight

§5. The unshifted moment of the weight and the
gradient term are controlled by the original energy. There is no
moving curvature supremum in this estimate.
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

theorem flux_turn_moment (S V Ω : Set E3) (f : E3 → ℝ) (hΩ : Ω ⊆ S) :
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    (∫⁻ x in Ω, (E |f x| * fluxTurnCurvature S V x)^2 ∂surfaceMeasure E3) ≤ 2 * W ∧
    (∫⁻ x in S, (E ‖gapBaseGradient S f x‖)^2 ∂surfaceMeasure E3) ≤ W := by
  intro W
  constructor
  · refine (lintegral_mono_set hΩ).trans ?_
    unfold W
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases h : x ∈ S ∩ interior V
    · have hA := gapBaseCurvature_nonneg S x
      have hb := mul_le_mul_of_nonneg_right
        (add_sq_le (a := 1) (b := gapBaseCurvature S x)) (sq_nonneg (f x))
      rw [fluxTurnCurvature,indicator_of_mem h,mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs,← ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + gapBaseCurvature S x),
        ← ENNReal.ofReal_mul (sq_nonneg _),fluxEnergy]
      conv_rhs =>
        lhs
        rw [← show E 2 = 2 by norm_num]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [hb,sq_nonneg ‖gapBaseGradient S f x‖])
    simp [fluxTurnCurvature,h]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_pow (norm_nonneg _),fluxEnergy]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

end RemovableSingularityLean.IntrinsicFlux
