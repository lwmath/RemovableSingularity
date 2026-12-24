/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRunning
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.OrderClosed

/-!
# Freezing the entry order near a nonexceptional configuration

§6. No separation uniform in the bias is needed here.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [TopologicalSpace X] {x : X}

theorem band_stable {r : ι → X → ℝ}
    (hx : i ∈ s) (hr : ∀ᶠ z in 𝓝 x, r i z = 0)
    (hp : ∀ y ∈ s, y ≠ i → 0 < r y x) (hc : ∀ y ∈ s, ContinuousAt (r y) x)
    (hinj : Set.InjOn (fun y => r y x) s) (hT : ∀ y ∈ s, r y x ≠ T) :
    let A := s.filter fun y => y ≠ i ∧ r y x < T
    let P := fun y => s.filter fun a => r a x < r y x
    ∀ᶠ z in 𝓝 x, (∀ y ∈ s, y ≠ i → 0 < r y z) ∧ Set.InjOn (fun y => r y z) s ∧
      (∀ y ∈ s, r y z ≠ T) ∧ (s.filter fun y => y ≠ i ∧ r y z < T) = A ∧
      ∀ y ∈ A, (s.filter fun a => r a z < r y z) = P y := by
  intro A P
  have hlt : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, ∀ a ∈ s, r a x < r y x → r a z < r y z := by
    refine (Finset.eventually_all _).mpr fun y hy =>
      (Finset.eventually_all _).mpr fun a ha => ?_
    by_cases h : r a x < r y x
    · exact ((hc a ha).eventually_lt (hc y hy) h).mono fun _ hz _ => hz
    exact Eventually.of_forall fun _ h' => (h h').elim
  have hcut : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, r y z ≠ T ∧ (r y z < T ↔ r y x < T) := by
    refine (Finset.eventually_all _).mpr fun y hy => ?_
    rcases (hT y hy).lt_or_gt with h|h
    · exact ((hc y hy).eventually (Iio_mem_nhds h)).mono fun _ hz =>
        ⟨ne_of_lt hz,iff_of_true hz h⟩
    exact ((hc y hy).eventually (Ioi_mem_nhds h)).mono fun _ hz =>
      ⟨ne_of_gt hz,iff_of_false (not_lt_of_ge (le_of_lt hz)) h.not_gt⟩
  filter_upwards [hr,hlt,hcut] with z hz' hl hq
  have inj : Set.InjOn (fun y => r y z) s := by
    intro a ha y hy he
    rcases lt_trichotomy (r a x) (r y x) with h|h|h
    · exact ((hl y hy a ha h).ne he).elim
    · exact hinj ha hy h
    exact ((hl a ha y hy h).ne he.symm).elim
  have hpos : ∀ y ∈ s, y ≠ i → 0 < r y z := fun y hy h =>
    hz'.symm.trans_lt (hl y hy i hx (hr.self_of_nhds.trans_lt (hp y hy h)))
  refine ⟨hpos,inj,(fun y hy => (hq y hy).1),
    filter_congr (fun y hy => and_congr_right' (hq y hy).2),?_⟩
  intro y hy
  have hy' := (mem_filter.mp hy).1
  refine filter_congr fun a ha => ⟨fun h => ?_,hl y hy' a ha⟩
  rcases lt_trichotomy (r a x) (r y x) with h'|h'|h'
  · exact h'
  · exact (h.ne (congrArg (fun b => r b z) (hinj ha hy' h'))).elim
  exact (h.not_gt (hl a ha y hy' h')).elim

end RemovableSingularityLean.Weights
