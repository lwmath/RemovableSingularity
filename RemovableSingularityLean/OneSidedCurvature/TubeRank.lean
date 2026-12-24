/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Ranks on the original surface

§4. Count the original fiber up to and
including the given point. Using extended cardinality keeps track
of possible infinite fibers until finiteness is proved locally.
On a patch the points strictly below the upper graph are exactly
the intervening sections.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set


open Filter Topology RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Rank before any graph removal, for a surface on the positive side. -/
@[expose] noncomputable def tubeRank (S : Set E3) (e : E3) (P : E3 → Plane) (x : E3) : ENat :=
  {z ∈ S | P z = P x ∧ ⟪e,z⟫ ≤ ⟪e,x⟫}.encard

variable {S : Set E3} {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
local notation "P" => i.toContinuousLinearMap.adjoint

theorem tube_rank_unique {x y : E3} (he : ‖e‖ = 1)
    (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : P x = P y) (hr : tubeRank S e P x = tubeRank S e P y)
    (hfin : tubeRank S e P x < ⊤) : x = y := by
  have hlt (a b : E3) (hb : b ∈ S) (hab : P a = P b)
      (hf : tubeRank S e P a < ⊤) (hh : ⟪e,a⟫ < ⟪e,b⟫) :
      tubeRank S e P a < tubeRank S e P b := by
    unfold tubeRank at *
    refine (encard_lt_top_iff.mp hf).encard_lt_encard ⟨?_,?_⟩
    · exact fun _ h => ⟨h.1,h.2.1.trans hab,h.2.2.trans hh.le⟩
    · exact fun h => hh.not_ge (h (show b ∈ {z ∈ S | P z = P b ∧ ⟪e,z⟫ ≤ ⟪e,b⟫} from
        ⟨hb,rfl,le_rfl⟩)).2.2
  rcases lt_trichotomy ⟪e,x⟫ ⟪e,y⟫ with h | h | h
  · exact ((hlt x y hy hxy hfin h).ne hr).elim
  · have h' := congrArg i hxy
    rw [white_projection_split he hi,white_projection_split he hi,h] at h'
    exact sub_left_inj.mp h'
  · exact ((hlt y x hx hxy.symm (hr ▸ hfin) h).ne hr.symm).elim

theorem tube_rank_section {D : Set Plane} {T : Set E3} {u : Plane → E3} {A : Set E3}
    {v : E3 → Plane → E3} (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ∀ y ∈ D, u y ∈ S ∧ P (u y) = y)
    (hT : ∀ y ∈ D, ∀ x, P x = y → (x ∈ T ↔ x ∈ S ∧ ⟪e,x⟫ < ⟪e,u y⟫))
    (hA : A.Finite) (hv : ∀ a ∈ A, ∀ y ∈ D, v a y ∈ T ∧ P (v a y) = y)
    (hcov : ∀ y ∈ D, ∀ x ∈ T, P x = y → ∃! a, a ∈ A ∧ v a y = x) :
    ∀ y ∈ D, tubeRank S e P (u y) = (A.ncard : ENat) + 1 := by
  intro y hy
  let L := (fun a => v a y) '' A
  have hiff (x) : x ∈ L ↔ x ∈ T ∧ P x = y := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact hv a ha y hy
    · rintro ⟨ht,hp⟩
      obtain ⟨a,⟨ha,hv'⟩,_⟩ := hcov y hy x ht hp
      exact ⟨a,ha,hv'⟩
  have hinj : InjOn (fun a => v a y) A := by
    intro a ha b hb hab
    obtain ⟨ht,hp⟩ := hv b hb y hy
    exact (hcov y hy _ ht hp).unique ⟨ha,hab⟩ ⟨hb,rfl⟩
  have hnot : u y ∉ L := by
    intro h
    obtain ⟨ht,hp⟩ := (hiff _).mp h
    exact lt_irrefl _ ((hT y hy _ hp).mp ht).2
  have heq : {x ∈ S | P x = P (u y) ∧ ⟪e,x⟫ ≤ ⟪e,u y⟫} = insert (u y) L := by
    ext x
    rw [(hu y hy).2,mem_insert_iff,hiff]
    constructor
    · rintro ⟨hx,hp,hle⟩
      rcases hle.eq_or_lt with h | h
      · have hv' := congrArg i (hp.trans (hu y hy).2.symm)
        rw [white_projection_split he hi,white_projection_split he hi,h] at hv'
        exact Or.inl (sub_left_inj.mp hv')
      · exact Or.inr ⟨(hT y hy x hp).mpr ⟨hx,h⟩,hp⟩
    · rintro (rfl | ⟨ht,hp⟩)
      · exact ⟨(hu _ hy).1,(hu _ hy).2,le_rfl⟩
      · obtain ⟨hx,h⟩ := (hT y hy x hp).mp ht
        exact ⟨hx,hp,h.le⟩
  rw [tubeRank,heq,encard_insert_of_notMem hnot,show L.encard = A.encard from hinj.encard_image,
    hA.cast_ncard_eq]


end RemovableSingularityLean.OneSidedCurvature
