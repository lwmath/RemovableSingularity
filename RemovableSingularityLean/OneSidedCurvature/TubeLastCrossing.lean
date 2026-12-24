/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# The last height crossing along a ray

§4. A ray reaching height four times the scale before
ending below twice the scale has a final crossing. The one-sided
descent bound gives a full scale of remaining length and a lower
height bound halfway through that scale.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_last_crossing {H : ℝ → ℝ} {a s t : ℝ} (ht : 0 < t) (ha : a ≤ s)
    (hc : ContinuousOn H (Icc a s))
    (hl : ∀ u ∈ Icc a s, ∀ v ∈ Icc a s, u ≤ v → H u - H v ≤ 2 * (v - u))
    (hs : H s < 2 * t) (hex : ∃ u ∈ Icc a s, 4 * t ≤ H u) :
    ∃ v ∈ Icc a s, H v = 4 * t ∧ v + t ≤ s ∧ 3 * t ≤ H (v + t / 2) ∧
      ∀ u ∈ Icc (v + t / 2) s, H u < 4 * t := by
  have hk : IsCompact (Icc a s ∩ H ⁻¹' Ici (4 * t)) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨u,hu,hu'⟩ := hex
  obtain ⟨v,hv⟩ := hk.exists_isGreatest ⟨u,hu,hu'⟩
  have hv' : v ∈ Icc a s := hv.1.1
  have hvs : 4 * t ≤ H v := hv.1.2
  have hhit : H v = 4 * t := by
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hv'.2 (hc.mono (Icc_subset_Icc_left hv'.1))
      (show 4 * t ∈ Icc (H s) (H v) from ⟨by linarith only [hs,ht],hvs⟩)
    have hzv : z ≤ v := hv.2 ⟨⟨hv'.1.trans hz.1,hz.2⟩,hz'.ge⟩
    exact (congrArg H (le_antisymm hz.1 hzv)).trans hz'
  have hlen : v + t ≤ s := by
    linarith only [hl v hv' s (right_mem_Icc.mpr ha) hv'.2,hhit,hs]
  have hmid : v + t / 2 ∈ Icc v s := ⟨by linarith only [ht],by linarith only [ht,hlen]⟩
  refine ⟨v,hv',hhit,hlen,?_,?_⟩
  · have hm := hl v hv' _ (Icc_subset_Icc_left hv'.1 hmid) hmid.1
    linarith only [hm,hhit]
  intro y hy
  have hvy : v < y := by linarith only [ht,hy.1]
  exact lt_of_not_ge fun h => hvy.not_ge (hv.2 ⟨⟨hv'.1.trans hvy.le,hy.2⟩,h⟩)

end RemovableSingularityLean.OneSidedCurvature
