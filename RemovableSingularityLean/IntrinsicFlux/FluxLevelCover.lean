/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelSlice
import RemovableSingularityLean.IntrinsicFlux.FluxCover
import RemovableSingularityLean.IntrinsicFlux.FluxImageCenter
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import Mathlib.Tactic.NormNum

/-!
# Disjoint chart images and coverage off the interface

§5. Every buffered exterior point away from a tie
has a label and no strict point is represented in two fans.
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
local notation "D" => fderiv ℝ

theorem flux_level_cover {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let M := fun p => (fun q => (A p q).1) '' massBeforeCut (fluxParams S P d k p (A p))
    (∀ p q : Z, p ≠ q → Disjoint (M p) (M q)) ∧
    ∀ x ∈ fluxOmega S P d k, x ∉ fluxInterface S s → closedBall x (13/4*d) ⊆ V →
      ∃ p : Z, x ∈ M p := by
  intro Z s M
  obtain ⟨hP,hPK,_,hsep,_,_,hb,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  have hi (p : Z) {u} (hu : u ∈ fluxParams S P d k p (A p)) :
      u ∈ massBeforeCut (fluxParams S P d k p (A p)) ↔ (A p u).1 ∉ fluxInterface S s := by
    refine flux_before_cut_iff (div_pos (mul_pos hk (cappedRadius_pos hs hd
      (hPS p.property.1))) (by norm_num)) ?_ hu
    intro θ hθ
    obtain ⟨ht,he,hx,hn,_⟩ := (hfan p p.property).2.2.2.2 θ hθ
    exact ⟨_,ht.2,he,hx,fun t h => (hn t h).1⟩
  constructor
  · intro p q hne
    obtain ⟨a,b,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan p p.property).1
    obtain ⟨c,e,η,hη,_,_,_,hB,h1,_⟩ := (hfan q q.property).1
    refine disjoint_left.mpr ?_
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩
    exact hne (Subtype.ext (flux_image_center hs hproper ho hPS hd hk hsep
      p.property.1 q.property.1 hδ hη hA hB (fun θ => congrArg Prod.fst (h0 θ))
      (fun θ => congrArg Prod.fst (h1 θ)) hu.1 hv.1 hvu.symm ((hi p hu.1).mp hu)))
  intro x hx hn hbuf
  have h := flux_cover (A := A) hP hd hk (fun y hy => ⟨(hb y hy).1,(hb y hy).2.2.2.2⟩)
    (fun p hp => (hfan p hp).2.1) hx hbuf
  obtain ⟨p,hp,u,hu,rfl⟩ := mem_iUnion₂.mp h
  exact ⟨⟨p,hp⟩,u,(hi ⟨p,hp⟩ hu).mpr hn,rfl⟩

end RemovableSingularityLean.IntrinsicFlux
