/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Nat.Find

/-!
# Measurable enumeration of the open arcs of each level

§5. A compact interval contained in a section of the
open set persists at all nearby levels. This gives measurable endpoint
functions for the component of each rational angle. Keep only the
first rational in each component and use empty intervals elsewhere.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology
open scoped Real

variable {I : ℝ → Set ℝ}

/-- Two fixed angles lie in the same component on an open set of levels. -/
private theorem flux_level_component_open (hI : IsOpen {z : ℝ × ℝ | z.2 ∈ I z.1})
    (x y : ℝ) : IsOpen {r | y ∈ connectedComponentIn (I r) x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have hx : x ∈ I r := connectedComponentIn_nonempty_iff.mp ⟨y,hr⟩
  have hseg : uIcc x y ⊆ I r :=
    (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
      (mem_connectedComponentIn hx) hr).trans (connectedComponentIn_subset _ _)
  have hp : {r} ×ˢ uIcc x y ⊆ {z : ℝ × ℝ | z.2 ∈ I z.1} := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t = r at ht
    subst t
    exact hseg hz
  obtain ⟨U,V,hU,_,hrU,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hI hp
  refine mem_of_superset (hU.mem_nhds (hrU (mem_singleton r))) ?_
  intro t ht
  have hs : uIcc x y ⊆ I t := fun z hz => hUV (a := (t,z)) ⟨ht,hV hz⟩
  exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hs right_mem_uIcc

/-- Adjoining the fixed angle gives a singleton when it is absent from the section. -/
private theorem flux_level_component_measurable (hI : IsOpen {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hsub : ∀ r, I r ⊆ Ioo (-π) π) (x : ℝ) :
    let C := fun r => insert x (connectedComponentIn (I r) x)
    Measurable (fun r => sInf (C r)) ∧ Measurable (fun r => sSup (C r)) := by
  intro C
  have hn (r) : (C r).Nonempty := ⟨x,mem_insert _ _⟩
  have hl (r) : BddBelow (C r) := bddBelow_insert.mpr
    ⟨-π,fun _ hy => (hsub r (connectedComponentIn_subset _ _ hy)).1.le⟩
  have hu (r) : BddAbove (C r) := bddAbove_insert.mpr
    ⟨π,fun _ hy => (hsub r (connectedComponentIn_subset _ _ hy)).2.le⟩
  have hopen (y) : IsOpen {r | y ∈ C r} := by
    by_cases hy : y = x
    · simp [C,hy]
    simpa only [C,mem_insert_iff,hy,false_or] using flux_level_component_open hI x y
  constructor
  · apply measurable_of_Iio
    intro z
    apply IsOpen.measurableSet
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    obtain ⟨y,hy,hz⟩ := (csInf_lt_iff (hl r) (hn r)).mp hr
    exact mem_of_superset ((hopen y).mem_nhds hy) fun t ht =>
      (csInf_lt_iff (hl t) (hn t)).mpr ⟨y,ht,hz⟩
  apply measurable_of_Ioi
  intro z
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  obtain ⟨y,hy,hz⟩ := (lt_csSup_iff (hu r) (hn r)).mp hr
  exact mem_of_superset ((hopen y).mem_nhds hy) fun t ht =>
    (lt_csSup_iff (hu t) (hn t)).mpr ⟨y,ht,hz⟩

private theorem flux_level_component_edges {S : Set ℝ} (ho : IsOpen S)
    (hs : S ⊆ Ioo (-π) π) {x : ℝ} (hx : x ∈ S) :
    let C := connectedComponentIn S x
    C = Ioo (sInf C) (sSup C) ∧ -π ≤ sInf C ∧ sSup C ≤ π ∧ sInf C ∉ S ∧ sSup C ∉ S := by
  intro C
  have hm : x ∈ C := mem_connectedComponentIn hx
  have hn : C.Nonempty := ⟨x,hm⟩
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  have hl : -π ∈ lowerBounds C := fun _ h => (hs (hCS h)).1.le
  have hu : π ∈ upperBounds C := fun _ h => (hs (hCS h)).2.le
  have hb : BddBelow C := ⟨_,hl⟩
  have ha : BddAbove C := ⟨_,hu⟩
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hsub : C ⊆ Ioo (sInf C) (sSup C) := by
    intro y hy
    obtain ⟨a,b,⟨hay,hyb⟩,hs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (hCS hy))
    have hab : Ioo a b ⊆ C := by
      unfold C
      rw [connectedComponentIn_eq hy]
      exact isPreconnected_Ioo.subset_connectedComponentIn ⟨hay,hyb⟩ hs'
    obtain ⟨u,hau,huy⟩ := exists_between hay
    obtain ⟨v,hyv,hvb⟩ := exists_between hyb
    exact ⟨(csInf_le hb (hab ⟨hau,huy.trans hyb⟩)).trans_lt huy,
      hyv.trans_le (le_csSup ha (hab ⟨hay.trans hyv,hvb⟩))⟩
  have hcl : closure C ∩ S ⊆ C :=
    IsPreconnected.subset_connectedComponentIn
      (hconn.2.subset_closure (subset_inter subset_closure hCS) inter_subset_left)
      ⟨subset_closure hm,hx⟩ inter_subset_right
  exact ⟨hsub.antisymm (hconn.Ioo_csInf_csSup_subset hb ha),le_csInf hn hl,csSup_le hn hu,
    fun h => lt_irrefl _ (hsub (hcl ⟨csInf_mem_closure hn hb,h⟩)).1,
    fun h => lt_irrefl _ (hsub (hcl ⟨csSup_mem_closure hn ha,h⟩)).2⟩

theorem flux_level_intervals (hI : IsOpen {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hsub : ∀ r, I r ⊆ Ioo (-π) π) :
    ∃ b c : ℕ → ℝ → ℝ, (∀ n, Measurable (b n) ∧ Measurable (c n)) ∧ ∀ r,
      I r = ⋃ n, Ioo (b n r) (c n r) ∧
      (∀ n m, n ≠ m → Disjoint (Ioo (b n r) (c n r)) (Ioo (b m r) (c m r))) ∧
      (∀ n, b n r < c n r →
        -π ≤ b n r ∧ c n r ≤ π ∧ b n r ∉ I r ∧ c n r ∉ I r) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat ℚ
  let q := fun n => (e n : ℝ)
  let C := fun n r => connectedComponentIn (I r) (q n)
  let B := fun n => {r | q n ∈ I r} \ ⋃ m < n, {r | q m ∈ C n r}
  let b := fun n r => if r ∈ B n then sInf (insert (q n) (C n r)) else 0
  let c := fun n r => if r ∈ B n then sSup (insert (q n) (C n r)) else 0
  have hB (n) : MeasurableSet (B n) := by
    have hu : IsOpen {r | q n ∈ I r} := hI.preimage (continuous_id.prodMk continuous_const)
    have hv : IsOpen (⋃ m < n, {r | q m ∈ C n r}) :=
      isOpen_iUnion fun m => isOpen_iUnion fun _ => flux_level_component_open hI (q n) (q m)
    exact hu.measurableSet.diff hv.measurableSet
  refine ⟨b,c,?_,?_⟩
  · intro n
    obtain ⟨hb,hc⟩ := flux_level_component_measurable hI hsub (q n)
    exact ⟨Measurable.ite (hB n) hb measurable_const,Measurable.ite (hB n) hc measurable_const⟩
  intro r
  have ho : IsOpen (I r) := hI.preimage (continuous_const.prodMk continuous_id)
  have hfull (n) (hn : r ∈ B n) :
      Ioo (b n r) (c n r) = C n r ∧
        -π ≤ b n r ∧ c n r ≤ π ∧ b n r ∉ I r ∧ c n r ∉ I r := by
    have hx : q n ∈ I r := hn.1
    have hi : insert (q n) (C n r) = C n r := insert_eq_of_mem (mem_connectedComponentIn hx)
    simp only [b,c,ite_eq_left hn,hi]
    obtain ⟨h,h'⟩ := flux_level_component_edges ho (hsub r) hx
    exact ⟨h.symm,h'⟩
  have hmem {n x} (hx : x ∈ Ioo (b n r) (c n r)) : r ∈ B n ∧ x ∈ C n r := by
    by_cases hn : r ∈ B n
    · exact ⟨hn,(hfull n hn).1 ▸ hx⟩
    simp [b,c,hn] at hx
  refine ⟨?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      have hex : ∃ n, q n ∈ connectedComponentIn (I r) x := by
        obtain ⟨h,_⟩ := flux_level_component_edges ho (hsub r) hx
        have hmem' := mem_connectedComponentIn hx
        rw [h] at hmem' ⊢
        obtain ⟨z,hz⟩ := exists_rat_btwn (hmem'.1.trans hmem'.2)
        obtain ⟨n,rfl⟩ := he z
        exact ⟨n,hz⟩
      let n := Nat.find hex
      have hn : q n ∈ connectedComponentIn (I r) x := Nat.find_spec hex
      have heq : connectedComponentIn (I r) x = C n r := connectedComponentIn_eq hn
      have hnB : r ∈ B n := by
        refine ⟨connectedComponentIn_subset (I r) x hn,?_⟩
        intro h
        obtain ⟨m,hm,hq⟩ := mem_iUnion₂.mp h
        exact Nat.find_min hex hm (heq.symm ▸ (show q m ∈ C n r from hq))
      apply mem_iUnion.mpr
      refine ⟨n,?_⟩
      rw [(hfull n hnB).1,← heq]
      exact mem_connectedComponentIn hx
    intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact connectedComponentIn_subset _ _ (hmem hn).2
  · intro n m hne
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hn,hxn⟩ := hmem hx
    obtain ⟨hm,hxm⟩ := hmem hy
    have heq : C n r = C m r :=
      (connectedComponentIn_eq hxn).trans (connectedComponentIn_eq hxm).symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hq : q n ∈ C m r := heq ▸ (show q n ∈ C n r from mem_connectedComponentIn hn.1)
      exact hm.2 (mem_iUnion₂.mpr ⟨n,hlt,hq⟩)
    have hq : q m ∈ C n r := heq.symm ▸ (show q m ∈ C m r from mem_connectedComponentIn hm.1)
    exact hn.2 (mem_iUnion₂.mpr ⟨m,hlt,hq⟩)
  intro n hlt
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hlt
  exact (hfull n (hmem hx).1).2

end RemovableSingularityLean.IntrinsicFlux
