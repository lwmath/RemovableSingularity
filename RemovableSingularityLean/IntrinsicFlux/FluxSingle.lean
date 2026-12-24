/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDouble

/-!
# The radius on an open cell

§5. At a point with only one incoming direction the
other profiles are strictly larger. The same branch represents the
radius in a neighborhood, with unit gradient throughout.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

variable {S : Set E3} {s : E3 → ℝ} {x : E3} {C : Set (E3 → ℝ)}

theorem flux_single (hx : x ∈ S) (hC : C.Finite)
    (hu : ∀ u ∈ C, ∀ v ∈ C, u x = v x → G S u x = G S v x → u = v)
    (hm : ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, s y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧ s y ≤ u y)
    (ha : ∀ᶠ y in 𝓝[S] x, ∀ v, v ∈ fluxIncoming S s y ↔
      ∃ u ∈ C, s y = u y ∧ G S u y = v)
    (hi : x ∉ fluxInterface S s) :
    ∃ u ∈ C, ∀ᶠ y in 𝓝[S] x, ContDiffAt ℝ 2 u y ∧ s y = u y ∧ ‖G S u y‖ = 1 ∧
      fluxIncoming S s y = {G S u y} ∧ y ∉ fluxInterface S s := by
  obtain ⟨⟨u,huc,he⟩,hc⟩ := hm.self_of_nhdsWithin hx
  have hsub : (fluxIncoming S s x).Subsingleton := by
    by_contra h
    exact hi ⟨hx,h⟩
  have hA := ha.self_of_nhdsWithin hx
  have ht : ∀ᶠ y in 𝓝[S] x, ∀ w ∈ C, s y = w y → w = u := by
    refine (eventually_all_finite hC).mpr fun w hw => ?_
    rcases (hc w hw).2.2.eq_or_lt with h|h
    · have hwu := hsub ((hA _).mpr ⟨w,hw,h,rfl⟩) ((hA _).mpr ⟨u,huc,he,rfl⟩)
      exact Eventually.of_forall fun _ _ => hu w hw u huc (h.symm.trans he) hwu
    rw [he] at h
    have hh := (hc u huc).1.continuousAt.eventually_lt (hc w hw).1.continuousAt h
    filter_upwards [hm,nhdsWithin_le_nhds hh] with y hmy hlt hwy
    exact (hlt.not_ge (hwy.symm.trans_le (hmy.2 u huc).2.2)).elim
  refine ⟨u,huc,?_⟩
  filter_upwards [hm,ha,ht] with y hmy hay hty
  obtain ⟨w,hw,hy⟩ := hmy.1
  have he' : s y = u y := (hty w hw hy) ▸ hy
  have hdir : fluxIncoming S s y = {G S u y} := by
    ext v
    rw [hay,mem_singleton_iff]
    constructor
    · rintro ⟨f,hf,hfy,rfl⟩
      rw [hty f hf hfy]
    · rintro rfl
      exact ⟨u,huc,he',rfl⟩
  exact ⟨(hmy.2 u huc).1,he',(hmy.2 u huc).2.1,hdir,
    fun h => h.2 (by rw [hdir]; exact subsingleton_singleton)⟩

end RemovableSingularityLean.IntrinsicFlux
