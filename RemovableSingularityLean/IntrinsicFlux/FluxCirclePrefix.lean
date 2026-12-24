/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalk
import Mathlib.Tactic.Linarith

/-!
# Stopping an arclength walk at any earlier time

§5. Locate the stopping coordinate by removing the
last arc while the preceding arcs suffice. Equality at a corner
therefore selects the terminal point of the preceding arc.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set

theorem flux_circle_prefix {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop}
    {T x y : ℝ} {p : List ι} {i j : ι} (hp : FluxShiftWalk L R T p i j x y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ (q : List ι) (k : ι) (z : ℝ), q.head? = some i ∧ q.getLast? = some k ∧ q.IsChain R ∧
      (∀ m ∈ q, 0 < L m) ∧ z ∈ Ioc 0 (L k) ∧ x+t = ((q.map L).sum - L k) + z := by
  obtain ⟨hi,hj,hc,hl,hx,hy,he⟩ := hp
  have hpos : 0 < x+t := add_pos_of_pos_of_nonneg hx.1 ht.1
  have hlen : x+t ≤ (p.map L).sum := by linarith only [ht.2,hy.2,he]
  clear hj he
  induction p using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton q k ih =>
    rcases le_or_gt (x+t) (q.map L).sum with hq|hq
    · have hne : q ≠ [] := by
        rintro rfl
        exact hpos.not_ge (by simpa using hq)
      rw [List.head?_append_of_ne_nil _ hne] at hi
      exact ih hi hc.left_of_append (fun m hm => hl m (List.mem_append_left _ hm)) hq
    have hs : ((q ++ [k]).map L).sum = (q.map L).sum + L k := by simp
    rw [hs] at hlen
    refine ⟨q ++ [k],k,x+t-(q.map L).sum,hi,by simp,hc,hl,
      ⟨sub_pos.mpr hq,by linarith only [hlen]⟩,?_⟩
    rw [hs,add_sub_cancel_right,add_sub_cancel]

end RemovableSingularityLean.IntrinsicFlux
