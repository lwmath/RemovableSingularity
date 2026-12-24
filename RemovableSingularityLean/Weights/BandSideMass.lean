/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSideBefore

/-!
# Splitting the pre-entry mass into the two sides of the base point
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric OrderedLine MeasureTheory
open scoped Topology

variable {s : Finset ℝ} {a m k : ℝ → ℝ} {y b θ T : ℝ}

theorem band_side_mass (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0)
    (m : ℝ → ℝ) (u : Bias) :
    (∑ b ∈ s with entryTime 0 (a b) u < entryTime 0 (a y) u, m b) =
      (∑ b ∈ bandNearSide s y, m b) +
        ∑ b ∈ bandOpposite s y with bandMeeting a y b < bandSideBias y u, m b := by
  let R := (bandOpposite s y).filter fun b => bandMeeting a y b < bandSideBias y u
  have hd : Disjoint (bandNearSide s y) R := by
    refine Finset.disjoint_left.mpr fun b hb hb' => ?_
    have h := (Finset.mem_filter.mp hb').1
    unfold bandNearSide at hb
    unfold bandOpposite at h
    split at h <;> rename_i hh
    · rw [ite_eq_left hh] at hb
      exact (Finset.mem_filter.mp h).2.not_ge (Finset.mem_filter.mp hb).2.1
    · rw [ite_eq_right hh] at hb
      exact (Finset.mem_filter.mp h).2.not_ge (Finset.mem_filter.mp hb).2.2
  rw [← Finset.sum_union hd]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  rw [Finset.mem_filter,Finset.mem_union,show b ∈ R ↔ _ from Finset.mem_filter]
  by_cases hb : b ∈ s
  · rw [and_iff_right hb]
    exact band_side_before ha h0 hz hy hne hb u
  · unfold bandNearSide bandOpposite
    split <;> simp [hb]

end RemovableSingularityLean.Weights
