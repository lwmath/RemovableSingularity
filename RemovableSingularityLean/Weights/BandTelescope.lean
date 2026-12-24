/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OrderedLine.Crossing
import Mathlib.Tactic.Abel

/-!
# Telescoping the contributions of successive entries

§6. For each fixed nonexceptional bias, remove the
last entering label. All earlier sets of predecessors stay fixed.
The labels themselves need not coincide with the current heights.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset

theorem band_telescope {ι E : Type*} [DecidableEq ι] [AddCommGroup E]
    (s : Finset ι) (r : ι → ℝ) (F : Finset ι → E) (hinj : Set.InjOn r s) :
    F s = F ∅ + ∑ y ∈ s, (F (insert y (s.filter fun z => r z < r y)) -
      F (s.filter fun z => r z < r y)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨y,hy,hmax⟩ := s.exists_max_image r h
    have hu : (s.filter fun z => r z < r y) = s.erase y := by
      ext z
      rw [mem_filter,mem_erase]
      exact ⟨fun hz => ⟨ne_of_apply_ne r hz.2.ne,hz.1⟩,fun hz =>
        ⟨hz.2,(hmax z hz.2).lt_of_ne fun he => hz.1 (hinj hz.2 hy he)⟩⟩
    have he (z) (hz : z ∈ s.erase y) :
        (s.filter fun w => r w < r z) = ((s.erase y).filter fun w => r w < r z) := by
      ext w
      simp only [mem_filter,mem_erase]
      exact ⟨fun hw => ⟨⟨ne_of_apply_ne r (hw.2.trans_le (hmax z (mem_erase.mp hz).2)).ne,
        hw.1⟩,hw.2⟩,fun hw => ⟨hw.1.2,hw.2⟩⟩
    have hi := ih _ (erase_ssubset hy) (hinj.mono (erase_subset _ _))
    have hsum : (∑ z ∈ s.erase y, (F (insert z (s.filter fun w => r w < r z)) -
        F (s.filter fun w => r w < r z))) = F (s.erase y) - F ∅ := by
      rw [eq_sub_iff_add_eq,add_comm]
      exact (congrArg (F ∅ + ·) (sum_congr rfl fun z hz => by rw [he z hz])).trans hi.symm
    rw [← add_sum_erase _ _ hy,hu,insert_erase hy,hsum]
    abel

end RemovableSingularityLean.Weights
