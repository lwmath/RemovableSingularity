/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Last minimizing time of a ray

The upper bound on the radius places every equality time in a
compact subinterval of the flow domain. The prefix property makes
the equality set the closed interval up to its largest element.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set

theorem flux_last {r : ℝ → ℝ} {l d : ℝ}
    (hc : ContinuousOn r (Ico 0 (2 * d)))
    (hb : ∀ t ∈ Ico 0 (2 * d), r t ≤ 5 / 4 * d)
    (he : r (2 * l) = l + 2 * l) (hl : 0 < l) (hld : 2 * l < 2 * d)
    (hp : ∀ T ∈ Ico 0 (2 * d), r T = l + T → ∀ t ∈ Icc 0 T, r t = l + t) :
    ∃ T ∈ Ico (2 * l) (2 * d), ∀ t ∈ Ico 0 (2 * d), r t = l + t ↔ t ≤ T := by
  let I := Icc 0 (5 / 4 * d)
  let Z := I ∩ (fun t => r t - (l + t)) ⁻¹' {0}
  have hi : I ⊆ Ico 0 (2 * d) :=
    fun _ h => ⟨h.1, h.2.trans_lt (by linarith only [hl, hld])⟩
  have hz (t) (ht : t ∈ Ico 0 (2 * d)) (h : r t = l + t) : t ∈ Z :=
    ⟨⟨ht.1, by linarith only [hl, hb t ht, h]⟩, sub_eq_zero.mpr h⟩
  have hstart := hz (2 * l) ⟨(mul_pos zero_lt_two hl).le, hld⟩ he
  have hcont : ContinuousOn (fun t => r t - (l + t)) I :=
    (hc.mono hi).sub (continuousOn_const.add continuousOn_id)
  have hk : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨T, hT, hmax⟩ := hk.exists_isMaxOn ⟨_, hstart⟩ continuousOn_id
  have htime := hi hT.1
  refine ⟨T, ⟨hmax hstart, htime.2⟩, ?_⟩
  intro t ht
  exact ⟨fun h => hmax (hz t ht h), fun h => hp T htime (sub_eq_zero.mp hT.2) t ⟨ht.1, h⟩⟩

end RemovableSingularityLean.IntrinsicFlux
