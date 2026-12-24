/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPsi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Power bounds and gain at a broken exponent

§6. The loss of at most one in the transition
primitive costs a factor exp 16. The gain is uniform in the position
of the transition and applies at any positive comparison radius.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory
open scoped Topology ContDiff Interval

theorem band_psi_bounds {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    {η t s : ℝ} (hη : 0 < η) (ht : 0 < t) (hs : 0 < s) (hs' : s ≤ 1) (ht' : t ≤ 1) :
    s ^ (-(η/2)) ≤ bandPsi φ η t s ∧ bandPsi φ η t s ≤ s ^ (-η) := by
  rcases le_total t s with h|h
  · rw [band_psi_full hc hm hl hr hη ht h]
    exact ⟨rpow_le_rpow_of_exponent_ge hs hs' (by linarith only [hη]),le_rfl⟩
  have hu := log_le_log hs h
  have hb := (band_primitive_bounds hc hm hl hr).2.2.1 _
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ η/32) (sub_nonpos.mpr hu))
  dsimp only at hb
  rw [bandPsi,rpow_def_of_pos hs,rpow_def_of_pos hs,exp_le_exp,exp_le_exp]
  constructor
  · linarith only [hb.2,mul_nonpos_of_nonneg_of_nonpos hη.le (log_nonpos ht.le ht')]
  linarith only [hb.1]

theorem band_psi_gain {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (η : ℝ) :
    bandPsi φ η t s * s ^ η ≤ exp 16 * (s/t) ^ (η/2) := by
  have hb := (band_primitive_bounds hc hm hl hr).2.2.2 (η/32 * (log s-log t))
  dsimp only at hb
  rw [bandPsi,rpow_def_of_pos hs,rpow_def_of_pos (div_pos hs ht),log_div hs.ne' ht.ne',
    ← exp_add,← exp_add,exp_le_exp]
  linarith only [hb]

end RemovableSingularityLean.Weights
