/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCutNear
public import RemovableSingularityLean.IntrinsicFlux.FluxSupport
import Mathlib.Tactic.Linarith

/-!
# Compact support in the relative graph domain

§5. Intersect the original test support with the closed
cutoff region. Continuity of the shifted radius is only needed
on that compact support.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => intrinsicEDist


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {b : ℝ}

theorem flux_cut_support (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hY : Y ⊆ S ∩ V) (hb : b ∈ Ioc (0:ℝ) (1/8))
    {f : E3 → ℝ} (hc : HasCompactSupport (S.domRestrict f))
    (hf : closure {x ∈ S | f x ≠ 0} ⊆ S ∩ V) :
    let s := fluxRadius S P d k
    let U := fluxTurnDomain S Y s b
    let χ := fluxTurnCut S Y s b
    HasCompactSupport (U.domRestrict (fun z => f z * χ z)) := by
  intro s U χ
  let C := closure {x ∈ S | f x ≠ 0}
  let D₀ := tubeCutDistance S Y 1
  let A₀ := {p ∈ C | D₀ p ≤ b*s p / 4}
  have hk : IsCompact C := flux_support_compact hc
  have hd : ContinuousOn D₀ C :=
    (tube_cut_distance_continuous hs).mono (hf.trans inter_subset_left)
  have hr : ContinuousOn s C := by
    intro x hx
    exact (flux_cut_near (Y := Y) hs (hf hx).1 hb
      (flux_cut_window hsel (hf hx) hb).1).1.mono (hf.trans inter_subset_left)
  have ha : IsCompact A₀ := by
    let : CompactSpace C := isCompact_iff_compactSpace.mp hk
    have h₁ : Continuous (fun x : C => D₀ x) := continuousOn_iff_continuous_domRestrict.mp hd
    have h₂ : Continuous (fun x : C => s x) := continuousOn_iff_continuous_domRestrict.mp hr
    have h₃ := (isClosed_le h₁ ((continuous_const.mul h₂).div_const 4 :
      Continuous (fun x : C => b*s x / 4))).isCompact.image continuous_subtype_val
    have he : A₀ = Subtype.val '' {x : C | D₀ x ≤ b*s x / 4} := by
      ext p
      exact ⟨fun h => ⟨⟨p,h.1⟩,h.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
    rw [he]
    exact h₃
  have hu : A₀ ⊆ U := fun p hp => flux_cut_inside hsel hY hb (hf hp.1) hp.2
  have hK : IsCompact ((Subtype.val : U → E3) ⁻¹' A₀) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
    · exact ha
    exact fun x hx => ⟨⟨x,hu hx⟩,rfl⟩
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro p hp
  change f p * χ p ≠ 0 at hp
  have hpc : (p:E3) ∈ C := subset_closure ⟨p.property.1,left_ne_zero_of_mul hp⟩
  refine ⟨hpc,?_⟩
  have hpos : 0 < b*s p := mul_pos hb.1 (flux_cut_window hsel (hf hpc) hb).1
  by_contra! h
  have hh : 2 ≤ 8*D₀ p / (b*s p) := (le_div_iff₀ hpos).mpr (by linarith only [h])
  apply right_ne_zero_of_mul hp
  unfold χ fluxTurnCut
  split
  · exact max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr hh))
  · rfl

end RemovableSingularityLean.IntrinsicFlux
