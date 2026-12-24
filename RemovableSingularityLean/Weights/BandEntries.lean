/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTelescope

/-!
# The running sum from the center and the entering labels

§6. Expand an arbitrary observable of the current
labels. The indicator includes the instant of entry, as in the
original closed moving interval.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset

theorem band_entries {ι E : Type*} [DecidableEq ι] [AddCommGroup E]
    {s : Finset ι} {r : ι → ℝ} {x : ι} {t T : ℝ} (F : Finset ι → E)
    (hx : x ∈ s) (hr : r x = 0) (hp : ∀ y ∈ s, y ≠ x → 0 < r y)
    (hinj : Set.InjOn r s) (hT : ∀ y ∈ s, r y ≠ T) (ht : t ∈ Set.Ioc 0 T) :
    F (s.filter fun z => r z ≤ t) = F {x} +
      ∑ y ∈ s with y ≠ x ∧ r y < T, (Set.Ici (r y)).indicator
        (fun _ => F (insert y (s.filter fun z => r z < r y)) -
          F (s.filter fun z => r z < r y)) t := by
  let A := s.filter fun z => z ≠ x ∧ r z < T
  let L := A.filter fun z => r z ≤ t
  have he : insert x L = s.filter fun z => r z ≤ t := by
    ext z
    simp only [L,A,mem_insert,mem_filter]
    constructor
    · rintro (rfl|⟨⟨hz,_⟩,hz'⟩)
      · exact ⟨hx,hr.trans_le ht.1.le⟩
      exact ⟨hz,hz'⟩
    exact fun hz => or_iff_not_imp_left.mpr fun hne =>
      ⟨⟨hz.1,hne,(hz.2.trans ht.2).lt_of_ne (hT z hz.1)⟩,hz.2⟩
  have hsub : (↑L : Set ι) ⊆ s := fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).1
  have hbefore (y) (hy : y ∈ L) :
      insert x (L.filter fun z => r z < r y) = s.filter fun z => r z < r y := by
    obtain ⟨hy',hyt⟩ := mem_filter.mp hy
    have hxy := hr.trans_lt (hp y (hsub hy) (mem_filter.mp hy').2.1)
    have hh := congrArg (fun U : Finset ι => U.filter fun z => r z < r y) he
    simp only [filter_insert,hxy,↓reduceIte,filter_filter] at hh
    exact hh.trans (filter_congr fun z _ => and_iff_right_of_imp
      (fun h => h.le.trans hyt))
  have h := band_telescope L r (fun U => F (insert x U)) (hinj.mono hsub)
  rw [← he,h]
  simp only [Set.indicator,Set.mem_Ici,← Finset.sum_filter]
  refine congrArg (F {x} + ·) (sum_congr rfl ?_)
  intro y hy
  rw [Finset.insert_comm,hbefore y hy]

end RemovableSingularityLean.Weights
