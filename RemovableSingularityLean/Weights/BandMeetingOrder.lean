/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideBias

/-!
# Ordering the meeting times on the opposite side

§6. Strict order and the fixed central label preserve
the order of absolute heights on either side of the origin. Hence
the preceding labels at a meeting are independent of the frame.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset

variable {s : Finset ℝ} {a : ℝ → ℝ} {y b : ℝ}

theorem band_meeting_lt {c : ℝ} (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0)
    (hb : b ∈ bandOpposite s y) (hc : c ∈ bandOpposite s y) :
    bandMeeting a y b < bandMeeting a y c ↔ |b| < |c| := by
  have hp : 0 < |a y| := abs_pos.mpr fun h => hne (ha.injOn hy h0 (h.trans hz.symm))
  unfold bandMeeting
  rw [div_lt_div_iff₀ (add_pos_of_pos_of_nonneg hp (abs_nonneg _))
    (add_pos_of_pos_of_nonneg hp (abs_nonneg _)), mul_add, mul_add, mul_comm |a c| |a b|,
    add_lt_add_iff_right, mul_lt_mul_iff_left₀ hp]
  by_cases h : 0 < y
  · rw [bandOpposite, ite_eq_left h, mem_filter] at hb hc
    rw [abs_of_neg hb.2, abs_of_neg hc.2, abs_of_neg ((ha hb.1 h0 hb.2).trans_eq hz),
      abs_of_neg ((ha hc.1 h0 hc.2).trans_eq hz), neg_lt_neg_iff, neg_lt_neg_iff]
    exact ha.lt_iff_lt hc.1 hb.1
  · rw [bandOpposite, ite_eq_right h, mem_filter] at hb hc
    rw [abs_of_pos hb.2, abs_of_pos hc.2, abs_of_pos (hz.symm.trans_lt (ha h0 hb.1 hb.2)),
      abs_of_pos (hz.symm.trans_lt (ha h0 hc.1 hc.2))]
    exact ha.lt_iff_lt hb.1 hc.1

theorem band_meeting_inj (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0) :
    Set.InjOn (bandMeeting a y) (bandOpposite s y) := by
  intro b hb c hc he
  have hab : |b| = |c| := le_antisymm
    (le_of_not_gt fun h => he.symm.not_lt ((band_meeting_lt ha h0 hz hy hne hc hb).mpr h))
    (le_of_not_gt fun h => he.not_lt ((band_meeting_lt ha h0 hz hy hne hb hc).mpr h))
  by_cases h : 0 < y
  · rw [bandOpposite, ite_eq_left h, Finset.mem_coe, mem_filter] at hb hc
    rwa [abs_of_neg hb.2, abs_of_neg hc.2, neg_inj] at hab
  · rw [bandOpposite, ite_eq_right h, Finset.mem_coe, mem_filter] at hb hc
    rwa [abs_of_pos hb.2, abs_of_pos hc.2] at hab

end RemovableSingularityLean.Weights
