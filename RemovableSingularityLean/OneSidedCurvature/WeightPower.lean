/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power of a height cutoff

§4. The constant multiplying the weighted tilt and mass
depends on the cutoff bound, p and s, independently of the height.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

theorem weight_power_eq {H s : ℝ} (hH : 0 < H) (hs : 0 < s) (p : ℝ) :
    (H ^ (-p / s)) ^ s = H ^ (-p) := by
  rw [← Real.rpow_mul hH.le, div_mul_cancel₀ _ hs.ne']

theorem weight_power {L p s : ℝ} (hL : 0 ≤ L) (hp : 0 < p) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H z u g : ℝ}, 0 < H → 0 ≤ z → 0 ≤ u → u ≤ H ^ (-p / s) →
      0 ≤ g → g ≤ H ^ (-p / s) * (L + 2 * (p / s) * z) →
      g ^ s + u ^ s ≤ C * (H ^ (-p) * z ^ s) + C * H ^ (-p) := by
  let A := L + 2 * (p / s)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A ^ s + 1, by positivity, ?_⟩
  intro H z u g hH hz hu hu' hg hg'
  have hu₀ := (Real.rpow_le_rpow hu hu' hs.le).trans_eq (weight_power_eq hH hs p)
  have hg₀ := Real.rpow_le_rpow hg hg' hs.le
  rw [Real.mul_rpow (by positivity) (by positivity), weight_power_eq hH hs] at hg₀
  rcases le_total z 1 with hz' | hz'
  · have hb : L + 2 * (p / s) * z ≤ A :=
      add_le_add_right (mul_le_of_le_one_right (by positivity) hz') _
    have hb' := Real.rpow_le_rpow (by positivity) hb hs.le
    have hc := hg₀.trans (mul_le_mul_of_nonneg_left hb' (by positivity))
    have hd : 0 ≤ (A ^ s + 1) * (H ^ (-p) * z ^ s) := by positivity
    linarith only [hc, hu₀, hd]
  · have hb : L + 2 * (p / s) * z ≤ A * z := by
      unfold A
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right hL hz') _
    have hb' := Real.rpow_le_rpow (by positivity) hb hs.le
    rw [Real.mul_rpow hA.le hz] at hb'
    have hc := hg₀.trans (mul_le_mul_of_nonneg_left hb' (by positivity))
    have hd : 0 ≤ H ^ (-p) * z ^ s := by positivity
    have he : 0 ≤ A ^ s * H ^ (-p) := by positivity
    linarith only [hc, hu₀, hd, he]

end RemovableSingularityLean.OneSidedCurvature
