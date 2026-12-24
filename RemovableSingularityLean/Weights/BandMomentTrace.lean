/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentSlope
public import RemovableSingularityLean.IntrinsicFlux.FluxJumpTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the interface mass of the unmodified test

§5 and §7. Compare the two traces in the same angular
charts and with the same stopping times. The lower bound b ≥ η/2
is uniform up to the interfaces.
-/

public section

namespace RemovableSingularityLean.Weights

open Real MeasureTheory IntrinsicFlux
open scoped ENNReal ContDiff

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

theorem band_moment_trace {φ : ℝ → ℝ} {η : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (t : ℝ)
    {s : E3 → ℝ} (hs : ∀ x, 0 ≤ s x) (f : E3 → ℝ)
    (Z : Set E3) (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ) :
    let g := fun x => f x * √(bandMomentSlope φ η t (s x))
    E (η/2) * fluxTraceSum Z A T (fun x => f x ^ 2 / s x) ≤
      fluxTraceSum Z A T (fun x => g x ^ 2 / s x) := by
  intro g
  unfold fluxTraceSum
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  unfold fluxScalarTrace
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun θ => ?_
  unfold fluxScalarWeight
  rw [← ENNReal.ofReal_mul (half_pos hη).le,← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  let x := (A p (T p θ,θ)).1
  have hb := (band_moment_slope hc hmon hl hr hη t (s x)).1
  change η/2 * (f x ^ 2 / s x) ≤ g x ^ 2 / s x
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (hs x)
  unfold g
  rw [mul_pow,sq_sqrt ((half_pos hη).le.trans hb),mul_comm]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end RemovableSingularityLean.Weights
