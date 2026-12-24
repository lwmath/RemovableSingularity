/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxParams
public import RemovableSingularityLean.OneSidedCurvature.MassBeforeCut
public import RemovableSingularityLean.IntrinsicFlux.FluxDouble

/-!
# Radial sections of the shifted cells

§5. Past the core, each ray retains its last minimizing
parameter. Removing that endpoint gives the part off the interface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped Real

local notation "R" => cappedRadius
local notation "Q" => ℝ × ℝ

variable {S P : Set E3} {p : E3} {d k : ℝ} {A : Q → E3 × E3}

theorem flux_params_slice {θ T : ℝ} (hθ : θ ∈ Ioc (-π) π) (hT : T < 2 * d) :
    let l := k * R S d p / 20
    0 < l →
    (∀ t ∈ Ico 0 (2 * d), fluxRadius S P d k (A (t, θ)).1 = l + t ↔ t ≤ T) →
    {r | (r, θ) ∈ fluxParams S P d k p A} = Ioc l T ∧
    {r | (r, θ) ∈ massBeforeCut (fluxParams S P d k p A)} = Ioo l T := by
  intro l hl hstop
  have hm (r : ℝ) : (r, θ) ∈ fluxParams S P d k p A ↔ r ∈ Ioc l T := by
    constructor
    · rintro ⟨⟨⟨hr, hu⟩, _⟩, he⟩
      exact ⟨hr, (hstop r ⟨(hl.trans hr).le, hu⟩).mp he⟩
    · rintro ⟨hr, hu⟩
      have ht := hu.trans_lt hT
      exact ⟨⟨⟨hr, ht⟩, hθ⟩, (hstop r ⟨(hl.trans hr).le, ht⟩).mpr hu⟩
  refine ⟨Set.ext hm, Set.ext fun r => ?_⟩
  constructor
  · rintro ⟨hr, u, hru, hu⟩
    exact ⟨((hm r).mp hr).1, hru.trans_le ((hm u).mp hu).2⟩
  · rintro ⟨hr, ht⟩
    exact ⟨(hm r).mpr ⟨hr, ht.le⟩, T, ht, (hm T).mpr ⟨hr.trans ht, le_rfl⟩⟩

theorem flux_before_cut_iff :
    let l := k * R S d p / 20
    let s := fluxRadius S P d k
    0 < l →
    (∀ θ ∈ Ioc (-π) π, ∃ T, T < 2 * d ∧
      (∀ t ∈ Ico 0 (2 * d), s (A (t, θ)).1 = l + t ↔ t ≤ T) ∧
      (A (T, θ)).1 ∈ fluxInterface S s ∧
      ∀ t ∈ Ioo 0 T, (A (t, θ)).1 ∉ fluxInterface S s) →
    ∀ {q : Q}, q ∈ fluxParams S P d k p A →
      (q ∈ massBeforeCut (fluxParams S P d k p A) ↔ (A q).1 ∉ fluxInterface S s) := by
  intro l s hl hfan
  rintro ⟨r, θ⟩ hq
  obtain ⟨T, hT, hstop, hend, hint⟩ := hfan θ hq.1.2
  obtain ⟨hsec, hcut⟩ := flux_params_slice (A := A) (P := P) (p := p) (k := k)
    hq.1.2 hT hl hstop
  have hr : r ∈ Ioc l T := (Set.ext_iff.mp hsec r).mp hq
  refine (Set.ext_iff.mp hcut r).trans ⟨fun h => hint r ⟨hl.trans h.1, h.2⟩, fun h => ?_⟩
  exact ⟨hr.1, hr.2.lt_of_ne (by rintro rfl; exact h hend)⟩

end RemovableSingularityLean.IntrinsicFlux
