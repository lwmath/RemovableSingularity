/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftRel
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurability of the displacement relation

§5. Fix the list of arcs and both labels. The displacement
and the two interior positions recover the time, level and two
arclength coordinates. The image of this Borel set of walks is
therefore Borel, and the possible lists and labels are countable.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set OneSidedCurvature

local notation "Q" => ℝ × ℝ

theorem flux_shift_rel_measurable_of_injective {ι : Type} [Countable ι]
    {L : ι → ℝ → ℝ} {g : ι → Q → E3} {B : Set ℝ}
    (hL : ∀ i, Measurable (L i)) (hg : ∀ i, Measurable (g i)) (hB : MeasurableSet B)
    (hinj : ∀ i, ∀ u v : Q, u.2 ∈ Ioo 0 (L i u.1) → v.2 ∈ Ioo 0 (L i v.1) →
      g i u = g i v → u = v) :
    MeasurableSet {z : ℝ × E3 × E3 | FluxShiftRel L g B z.1 z.2.1 z.2.2} := by
  let R := FluxArcNext L g
  let D := fun p i j => {z : ℝ × Q × ℝ | 0 ≤ z.1 ∧ z.2.1.1 ∈ B ∧
    FluxShiftWalk (fun k => L k z.2.1.1) (R z.2.1.1) z.1 p i j z.2.1.2 z.2.2}
  let F := fun i j (z : ℝ × Q × ℝ) => (z.1,g i z.2.1,g j (z.2.1.1,z.2.2))
  have hR (i j) : MeasurableSet {r | R r i j} :=
    (measurableSet_lt measurable_const (hL i)).inter
      ((measurableSet_lt measurable_const (hL j)).inter (measurableSet_eq_fun
        ((hg i).comp (measurable_id.prodMk (hL i)))
        ((hg j).comp (measurable_id.prodMk measurable_const))))
  have hD (p i j) : MeasurableSet (D p i j) :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((hB.preimage measurable_snd.fst.fst).inter
        (flux_shift_walk_measurable hL hR p i j measurable_snd.fst.fst measurable_fst
          measurable_snd.fst.snd measurable_snd.snd))
  have hF (i j) : Measurable (F i j) :=
    measurable_fst.prodMk (((hg i).comp measurable_snd.fst).prodMk
      ((hg j).comp (measurable_snd.fst.fst.prodMk measurable_snd.snd)))
  have hi (p i j) : InjOn (F i j) (D p i j) := by
    intro z hz w hw he
    obtain ⟨_,_,_,_,hzu,hzv,_⟩ := hz.2.2
    obtain ⟨_,_,_,_,hwu,hwv,_⟩ := hw.2.2
    have hu := hinj i z.2.1 w.2.1 hzu hwu (congrArg (fun q => q.2.1) he)
    have hv := hinj j (z.2.1.1,z.2.2) (w.2.1.1,w.2.2) hzv hwv (congrArg (fun q => q.2.2) he)
    have ht := congrArg Prod.fst he
    have hy := congrArg Prod.snd hv
    exact Prod.ext ht (Prod.ext hu hy)
  have he : {z : ℝ × E3 × E3 | FluxShiftRel L g B z.1 z.2.1 z.2.2} =
      ⋃ p, ⋃ i, ⋃ j, F i j '' D p i j := by
    ext z
    constructor
    · rintro ⟨ht,r,hr,p,i,j,u,v,hw,hx,hy⟩
      exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,
        (z.1,(r,u),v),⟨ht,hr,hw⟩,Prod.ext rfl (Prod.ext hx hy)⟩⟩⟩
    intro h
    obtain ⟨p,hp⟩ := mem_iUnion.mp h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    obtain ⟨w,⟨ht,hr,hw⟩,rfl⟩ := hj
    exact ⟨ht,w.2.1.1,hr,p,i,j,w.2.1.2,w.2.2,hw,rfl,rfl⟩
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (hD p i j).image_of_measurable_injOn (hF i j) (hi p i j)

theorem flux_shift_rel_measurable {S V K P : Set E3} {H d k : ℝ}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : fluxContributing S P V d k → ℝ}
    {a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet {z : ℝ × E3 × E3 | FluxShiftRel L g B z.1 z.2.1 z.2.2} := by
  have hz : (fluxContributing S P V d k).Finite := hsel.1.subset fun _ hp => hp.1
  let _ := hz.fintype
  refine flux_shift_rel_measurable_of_injective (fun i => ((ha.2 i.1).1 i.2).2.2.1)
    (fun i => ((ha.2 i.1).1 i.2).2.2.2) hB ?_
  intro i u v hu hv he
  exact (flux_open_injective ha (i := i) (j := i) (u := u) (v := v) hu hv he).2

end RemovableSingularityLean.IntrinsicFlux
