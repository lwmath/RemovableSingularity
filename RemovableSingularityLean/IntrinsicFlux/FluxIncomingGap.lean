/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDouble

/-!
# Local separation of incoming directions

§5. Profiles with different values at the base
point cannot tie nearby. Two distinct profiles with the same value
have different gradients, so finiteness gives a common positive lower
bound on the jumps, including at a vertex.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature

local notation "G" => gapBaseGradient

theorem flux_incoming_gap {S : Set E3} {s : E3 → ℝ} {x : E3} {C : Set (E3 → ℝ)}
    (hs : embedded_surface S) (hx : x ∈ S) (hC : C.Finite)
    (hu : ∀ u ∈ C, ∀ v ∈ C, u x = v x → G S u x = G S v x → u = v)
    (hm : ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, s y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧ s y ≤ u y)
    (ha : ∀ᶠ y in 𝓝[S] x, ∀ v, v ∈ fluxIncoming S s y ↔
      ∃ u ∈ C, s y = u y ∧ G S u y = v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝[S] x, ∀ v ∈ fluxIncoming S s y, ∀ w ∈ fluxIncoming S s y,
      v ≠ w → ε ≤ ‖v-w‖ := by
  have hc := (hm.self_of_nhdsWithin hx).2
  have hgap : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ u ∈ C, ∀ v ∈ C, ∀ᶠ y in 𝓝[S] x,
      u y = v y → u ≠ v → ε ≤ ‖G S u y - G S v y‖ := by
    refine (eventually_all_finite hC).mpr fun u h₁ => (eventually_all_finite hC).mpr fun v h₂ => ?_
    by_cases he : u x = v x
    · by_cases huv : u = v
      · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ h => (h huv).elim
      have hn : G S u x ≠ G S v x := fun h => huv (hu u h₁ v h₂ he h)
      have hd := (flux_gradient_continuous hs hx (hc u h₁).1).sub
        (flux_gradient_continuous hs hx (hc v h₂).1)
      have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with ε hε
      exact (hd.norm.eventually (lt_mem_nhds hε)).mono fun _ h _ _ => h.le
    have hne := ((hc u h₁).1.continuousAt.sub (hc v h₂).1.continuousAt).eventually_ne
      (sub_ne_zero.mpr he)
    exact Eventually.of_forall fun _ => (hne.filter_mono nhdsWithin_le_nhds).mono
      fun _ h heq _ => (h (sub_eq_zero.mpr heq)).elim
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he⟩ := (hpos.and hgap).exists
  have hsep : ∀ᶠ y in 𝓝[S] x, ∀ u ∈ C, ∀ v ∈ C, u y = v y → u ≠ v →
      ε ≤ ‖G S u y - G S v y‖ :=
    (eventually_all_finite hC).mpr fun u h => (eventually_all_finite hC).mpr (he u h)
  refine ⟨ε,hε,?_⟩
  filter_upwards [ha,hsep] with y hy h v hv w hw hne
  obtain ⟨u,hu,hu',rfl⟩ := (hy v).mp hv
  obtain ⟨z,hz,hz',rfl⟩ := (hy w).mp hw
  exact h u hu z hz (hu'.symm.trans hz') (fun heq => hne (heq ▸ rfl))

end RemovableSingularityLean.IntrinsicFlux
