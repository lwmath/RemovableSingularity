/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelEndpoints

/-!
# Comparing a meeting with the terminal cutoff

In either orientation a pair of labels meets before the cutoff
exactly when the distance between the labels is less than the cutoff.
-/

public section

namespace RemovableSingularityLean.Weights

theorem band_meeting_stop {a : ℝ → E3 → ℝ} {x : E3} {p q T : ℝ}
    (hap : a p x = p) (haq : a q x = q) (hp : 0 < p) (hq : q < 0) (ht : 0 < T) :
    (bandLabelMeet a p q x < bandLabelStop a T p x ↔ p - q < T) ∧
      (bandLabelMeet a q p x < bandLabelStop a T q x ↔ p - q < T) := by
  have h {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : c / (b + c) < 1 - b / T ↔ b + c < T := by
    rw [lt_sub_comm, one_sub_div (add_pos hb hc).ne', add_sub_cancel_right,
      div_lt_div_iff_of_pos_left hb ht (add_pos hb hc)]
  simp only [bandLabelMeet, bandMeeting, bandLabelStop, hap, haq, abs_of_pos hp, abs_of_neg hq]
  rw [sub_eq_add_neg p q]
  exact ⟨h hp (neg_pos.mpr hq), (h (neg_pos.mpr hq) hp).trans (by rw [add_comm])⟩

end RemovableSingularityLean.Weights
