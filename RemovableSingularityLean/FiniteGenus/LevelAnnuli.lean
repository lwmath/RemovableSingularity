/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.SignedCount
public import RemovableSingularityLean.FiniteGenus.LevelBands
import RemovableSingularityLean.FiniteGenus.LevelComponents
import RemovableSingularityLean.FiniteGenus.LevelCoordinates

/-!
# Annular neighborhoods of all interior components of a regular cut

§3. Work on the compactified window to identify the
components, then put the annuli back in the punctured window.
-/

public section

open Set Metric Topology

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {p : E3} {u : E3 → ℝ} {R ρ t : ℝ}

local notation "W" => (S ⊓ closedBall p R : Set E3)
local notation "K" => (insert p W : Set E3)
local notation "q" => (Subtype.mk p (mem_insert p W) : K)
local notation "U" => (u ∘ (Subtype.val : K → E3))
local notation "Γ" => outer_rim S p R
local notation "V" => level_rim S p R u t

theorem level_annuli_of_regular_height (hcircle : compact_curve_formula)
    (hcollar : signed_bicollar) (hs : embedded_surface S)
    (hp : proper_in S (ball p ρ \ {p})) (hρ : R < ρ) (hR : 0 < R)
    (ho : regular_radius S p R) (hcu : ContinuousOn u (closedBall p R))
    (hu : ∀ x ∈ W, ContDiffAt ℝ 1 u x) (h0 : u p = 0)
    (htreg : regular_height S p R u t) (ht : 0 < t) :
    level_annuli S p R u t := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp (compact_filled_window hp hρ)
  have hn : p ∉ S := fun h => (hp.1 h).2 rfl
  have hU : Continuous U := by
    refine continuousOn_iff_continuous_domRestrict.mp (hcu.mono ?_)
    rintro x (rfl | hx)
    · exact mem_closedBall_self hR.le
    · exact hx.2
  have hΓ : IsClosed Γ :=
    isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const
  have hcv : IsCompact V :=
    ((isClosed_eq hU continuous_const).union
      (hΓ.inter (isClosed_le continuous_const hU))).isCompact
  obtain ⟨C, hCV, hdis, hc, hC, hcharts, hall⟩ :=
    interior_level_components Γ hcv (charted_level_rim hs hn ho hu htreg h0 ht)
  let i := Set.inclusion (subset_insert p W)
  have hr : range i = {q}ᶜ := by
    rw [show i = Set.inclusion (subset_insert p W) from rfl, range_inclusion]
    ext x
    constructor
    · intro hx h
      change x.val ∈ W at hx
      rw [mem_singleton_iff.mp h] at hx
      exact hn hx.1
    · intro hx
      exact x.property.resolve_left (fun h => hx (mem_singleton_iff.mpr (Subtype.ext h)))
  have hi : IsOpenEmbedding i :=
    ⟨IsEmbedding.inclusion _, hr.symm ▸ isClosed_singleton.isOpen_compl⟩
  have he (x : K) (hx : x ∈ C) : u x.val = t :=
    (hCV hx).resolve_right (fun h => disjoint_left.mp hdis hx h.1)
  have hsub : C ⊆ range i := by
    rw [hr]
    intro x hx hxq
    have hh := he x hx
    rw [mem_singleton_iff.mp hxq] at hh
    exact ht.ne (h0.symm.trans hh)
  obtain ⟨n, e, hemb, hd, hmid, hfull⟩ := interior_level_bands hcircle hcollar hi hsub
    hc hcharts (fun y : K => u y.val - t) (level_coordinates hs hn hu htreg hC hCV hdis h0 ht)
  refine ⟨n, e, hemb, hd, fun j z => he _ (hmid j z), ?_⟩
  intro x hx h
  obtain ⟨hxC, heq⟩ := hall x hx h
  rw [← heq]
  exact hfull x hxC

end RemovableSingularityLean.FiniteGenus
