/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTelescope

/-!
# Changes at successive switch thresholds

§6. For each label below the threshold, its preceding
labels are unchanged by restricting the sum to this threshold.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset

theorem band_label_telescope {s : Finset ℝ} {d : ℝ → ℝ} (hd : Set.InjOn d s)
    (m : ℝ → ℝ) (F : ℝ → ℝ) (A v : ℝ) :
    F (A + ∑ b ∈ s with d b < v, m b) = F A + ∑ b ∈ s with d b < v,
      (let B := A + ∑ c ∈ s with d c < d b, m c
       F (B + m b) - F B) := by
  let t := s.filter fun b => d b < v
  have ht : t ⊆ s := filter_subset _ _
  have he := band_telescope t d (fun u => F (A + ∑ b ∈ u, m b)) (hd.mono ht)
  rw [sum_empty, add_zero] at he
  refine he.trans (congrArg (F A + ·) (sum_congr rfl fun b hb => ?_))
  have hp : (t.filter fun c => d c < d b) = s.filter fun c => d c < d b := by
    ext c
    simp only [t, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,h.2.trans (mem_filter.mp hb).2⟩,h.2⟩⟩
  have hn : b ∉ s.filter fun c => d c < d b := fun h => (mem_filter.mp h).2.false
  rw [hp, sum_insert hn, add_comm (m b), ← add_assoc]

end RemovableSingularityLean.Weights
