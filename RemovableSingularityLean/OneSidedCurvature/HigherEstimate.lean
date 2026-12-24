/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherTest
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import Mathlib.Tactic.Positivity

/-!
# Weighted estimate on a single test

§4. The two tested inequalities are explicit inputs.
The first contains the gradient of log V and the second still contains
the cross term of the stability test. The result holds for every
sufficiently small exponent, uniformly in the patch.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal ContDiff

local notation "E" => ENNReal.ofReal

theorem higher_weight_estimate {C Cs D : ℝ} (hC : 0 < C) (hS : 0 < Cs) (hD : 0 < D) :
    ∃ η₀ A : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < A ∧ ∀ {η : ℝ}, 0 < η → η < η₀ →
      ∀ {S P : Set E3} {μ : Measure E3} {V ζ : E3 → ℝ} {L : E3 → E3},
      let κ := gapBaseCurvature S
      let G := gapBaseGradient S ζ
      let X := ∫⁻ x in P, E (V x ^ (2 + η) * ζ x ^ 2) ∂μ
      embedded_surface S → P ⊆ S → MeasurableSet P → ContDiff ℝ 1 ζ → (∀ x, 0 ≤ ζ x) →
      (∀ x ∈ P, 0 ≤ V x ∧ V x ≤ D * (1 + κ x)) →
      E η * (∫⁻ x in P, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) ≤
        E C * X + E (C * η⁻¹) * (∫⁻ x in P, E (V x ^ η * ‖G x‖ ^ 2) ∂μ) →
      (∫⁻ x in P, E (κ x ^ 2 * (V x ^ (η / 2) * ζ x) ^ 2) ∂μ) ≤
        E Cs * (∫⁻ x in P, E (V x ^ η *
          (‖(η / 2 * ζ x) • L x + G x‖ ^ 2 + ζ x ^ 2)) ∂μ) →
      X ≠ ⊤ → X ≤ E A * (∫⁻ x in P, E ((D * (1 + κ x)) ^ η *
        (‖G x‖ ^ 2 + ζ x ^ 2)) ∂μ) := by
  obtain ⟨η₀, A, h₀, h₁, hA, habs⟩ := higher_absorb hC hS hD
  refine ⟨η₀, A, h₀, h₁, hA, ?_⟩
  intro η hη hη' S P μ V ζ L κ G X hs hp hm hz hn hv hlog hstab hx
  let y := fun x => (D * (1 + κ x)) ^ η * (‖G x‖ ^ 2 + ζ x ^ 2)
  have hy : AEMeasurable y (μ.restrict P) :=
    (higher_weight_continuous hη hs hp hz).aemeasurable hm
  have hb (x) (hx : x ∈ P) := higher_test_bounds (G := G x) (L := L x) hD hη
    (hn x) (hv x hx).1 (hv x hx).2
  refine habs hη hη' (W := ∫⁻ x in P, E (κ x ^ 2 * (V x ^ (η / 2) * ζ x) ^ 2) ∂μ)
    (Z := ∫⁻ x in P, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) hx ?_ ?_ ?_
  · rw [← one_mul X, ← ENNReal.ofReal_one]
    refine higher_lintegral_split hm zero_le_one (by positivity) (by positivity) hy ?_
    intro x h
    rw [one_mul]
    exact (hb x h).1
  · refine hstab.trans (mul_le_mul_right ?_ _)
    rw [← one_mul (∫⁻ x in P, _ ∂μ), ← ENNReal.ofReal_one]
    refine higher_lintegral_split hm zero_le_one (sq_nonneg _) (by norm_num) hy ?_
    intro x h
    rw [one_mul]
    exact (hb x h).2.2
  · refine hlog.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    refine setLIntegral_mono' hm fun x h => ?_
    exact ENNReal.ofReal_le_ofReal (hb x h).2.1

end RemovableSingularityLean.OneSidedCurvature
