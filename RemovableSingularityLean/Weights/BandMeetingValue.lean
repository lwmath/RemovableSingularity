/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSidePieces
public import RemovableSingularityLean.Weights.BandSwitchDrop

/-!
# Changes at a meeting from either side

§6. Both labels enter at the length p − q, with the
mass strictly between them already present. The mixed difference
is symmetric in the two entering masses.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset OrderedLine

private theorem band_meeting_mass (s : Finset ℝ) (m : ℝ → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : q < 0) :
    bandSidePrior s m p q = switchMass s m (p,q) ∧
      bandSidePrior s m q p = switchMass s m (p,q) := by
  simp only [bandSidePrior, bandSideBase, bandNearSide, bandOpposite, switchMass,
    ite_eq_left hp, ite_eq_right hq.not_gt, filter_filter, sum_filter, ← sum_add_distrib]
  constructor
  · refine sum_congr rfl fun z _ => ?_
    rcases lt_or_ge z 0 with hz | hz
    · simp [hz, hz.not_ge, hz.trans hp, abs_of_neg hz, abs_of_neg hq]
    · simp [hz, hz.not_gt, hq.trans_le hz]
  · refine sum_congr rfl fun z _ => ?_
    rcases lt_or_ge 0 z with hz | hz
    · simp [hz, hz.not_ge, hq.trans hz, abs_of_pos hz, abs_of_pos hp]
    · simp [hz, hz.not_gt, hz.trans_lt hp]

private theorem band_meeting_length {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    b / (1 - c / (b+c)) = b+c := by
  have h := add_pos hb hc
  rw [← div_self h.ne', ← sub_div, add_sub_cancel_right, div_eq_iff (div_pos hb h).ne',
    mul_div_cancel₀ _ h.ne']

theorem band_meeting_value {s : Finset ℝ} {a : ℝ → ℝ} {p q : ℝ}
    (ha : ∀ b ∈ s, a b = b) (hp : p ∈ s) (hq : q ∈ s) (hp' : 0 < p) (hq' : q < 0)
    (m k : ℝ → ℝ) (θ : ℝ) :
    bandSideChange s a m k θ p q (bandMeeting a p q) = -bandSwitchDrop s m k θ (p,q) ∧
      bandSideChange s a m k θ q p (bandMeeting a q p) = -bandSwitchDrop s m k θ (p,q) := by
  obtain ⟨h₁,h₂⟩ := band_meeting_mass s m hp' hq'
  have ht : |a p| / (1 - bandMeeting a p q) = p - q := by
    rw [bandMeeting, ha p hp, ha q hq, abs_of_pos hp', abs_of_neg hq',
      band_meeting_length hp' (neg_pos.mpr hq'), sub_eq_add_neg]
  have hu : |a q| / (1 - bandMeeting a q p) = p - q := by
    rw [bandMeeting, ha p hp, ha q hq, abs_of_pos hp', abs_of_neg hq',
      band_meeting_length (neg_pos.mpr hq') hp', add_comm, sub_eq_add_neg]
  simp only [bandSideChange, bandSideJump, h₁, h₂, ht, hu]
  constructor
  · rw [bandSwitchDrop, neg_sub]
    rfl
  · rw [bandSwitchDrop, massDrop_switch, neg_sub]
    rfl

end RemovableSingularityLean.Weights
