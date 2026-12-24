/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CountChart

/-!
# Accumulation at the chart centre

§1. The shrinking chart used for the count preserves
accumulation at the puncture at every positive dilation.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Set Metric Filter Topology

theorem count_chart_closure {N : Type*} [TopologicalSpace N]
    {e : OpenPartialHomeomorph N E3} {p : N} {S : Set N} {t : ℝ}
    (hep : p ∈ e.source) (ht : 0 < t) (hp : p ∈ closure S) :
    (0 : E3) ∈ closure (((fun y : E3 => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩
      ball (0 : E3) 1) := by
  let β := fun x => t⁻¹ • (e x - e p)
  have hc : ContinuousAt β p :=
    ((e.continuousAt hep).sub (continuousAt_const (y := e p))).const_smul t⁻¹
  have hz : β p = 0 := by simp [β]
  rw [mem_closure_iff_nhds] at hp ⊢
  intro U hU
  have hn : U ∩ ball (0 : E3) 1 ∈ 𝓝 (β p) := by
    rw [hz]
    exact inter_mem hU (ball_mem_nhds _ one_pos)
  obtain ⟨x, ⟨hx, hx'⟩, hS⟩ := hp _ (inter_mem (hc.preimage_mem_nhds hn)
    (e.open_source.mem_nhds hep))
  refine ⟨β x, hx.1, ⟨x, ⟨hS, hx'⟩, ?_⟩, hx.2⟩
  simp [β, smul_smul, ht.ne']

end RemovableSingularityLean.FiniteGenus
