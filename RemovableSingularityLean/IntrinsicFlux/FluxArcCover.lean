/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLabelFamily
import RemovableSingularityLean.IntrinsicFlux.FluxLabelPiece
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Two distinct labels on disjoint pieces

§5. Enumerate ordered pairs of charts and
keep the first pair with distinct parameters. The centers alone need
not distinguish the two arrivals.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open Function

theorem flux_arc_cover {S Z : Set E3} {s : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {G : E3 × ℝ → E3 → Q} {γ : ℝ → E3} {I : Set ℝ}
    (hZ : Z.Countable) (hI : MeasurableSet I) (hn : I.Nonempty) (hγ : ContinuousOn γ I)
    (hc : ∀ q ∈ Z ×ˢ Ioc (-π) π, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q))
    (hX : ∀ p ∈ Z, ∀ θ ∈ Ioc (-π) π, ContinuousAt (fun z => (A p z).1) (T p θ,θ))
    (hY : ∀ p ∈ Z, Measurable ((Ioc (-π) π).domRestrict
      (fun θ => (fluxEndpoint A T (p,θ)).1))) :
    let Y := fluxEndpoint A T
    let J := Z ×ˢ Ioc (-π) π
    (∀ t ∈ I, ∃ q ∈ J, ∃ r ∈ J, q ≠ r ∧ (Y q).1 = γ t ∧ (Y r).1 = γ t) →
    ∃ (B : ℕ → Set ℝ) (p p' : ℕ → E3) (a b : ℕ → ℝ → ℝ),
      (⋃ n, B n) = I ∧ Pairwise (Disjoint on B) ∧
      ∀ n, p n ∈ Z ∧ p' n ∈ Z ∧ MeasurableSet (B n) ∧
        ContinuousOn (a n) (B n) ∧ ContinuousOn (b n) (B n) ∧
        ∀ t ∈ B n, let q := (p n,a n t)
                    let r := (p' n,b n t)
                    q ∈ J ∧ r ∈ J ∧ q ≠ r ∧ (Y q).1 = γ t ∧ (Y r).1 = γ t := by
  intro Y J ht
  obtain ⟨C,D,α,hC,hCZ,hd,hcov⟩ := flux_label_family hZ hI hγ hc hX hY
  have hnC : C.Nonempty := by
    obtain ⟨t,hit⟩ := hn
    obtain ⟨q,hq,r,_,_,he,_⟩ := ht t hit
    obtain ⟨i,hi,_⟩ := hcov t hit q hq he
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := (hC.prod hC).exists_eq_range (hnC.prod hnC)
  have hi' (n) : i n ∈ C ×ˢ C := hi.symm ▸ mem_range_self n
  let L := fun n => {t ∈ D (i n).1 ∩ D (i n).2 |
    ((i n).1.1,α (i n).1 t) ≠ ((i n).2.1,α (i n).2 t)}
  have hm (n) : MeasurableSet (L n) := by
    obtain ⟨hu,ha,_⟩ := hd _ (hi' n).1
    obtain ⟨hv,hb,_⟩ := hd _ (hi' n).2
    exact flux_label_separate (hu.inter hv) (ha.mono inter_subset_left) (hb.mono inter_subset_right)
  refine ⟨disjointed L,fun n => (i n).1.1,fun n => (i n).2.1,
    fun n => α (i n).1,fun n => α (i n).2,?_,disjoint_disjointed L,?_⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n t h => (hd _ (hi' n).1).2.2 t h.1.1 |>.1) ?_
    intro t hit
    obtain ⟨q,hq,r,hr,hne,he,he'⟩ := ht t hit
    obtain ⟨u,hu,htu,eu⟩ := hcov t hit q hq he
    obtain ⟨v,hv,htv,ev⟩ := hcov t hit r hr he'
    obtain ⟨n,hen⟩ := (show (u,v) ∈ range i by rw [← hi]; exact ⟨hu,hv⟩)
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    unfold L
    rw [hen]
    exact ⟨⟨htu,htv⟩,fun h => hne (eu.symm.trans (h.trans ev))⟩
  intro n
  obtain ⟨_,ha,hu⟩ := hd _ (hi' n).1
  obtain ⟨_,hb,hv⟩ := hd _ (hi' n).2
  have hs := disjointed_subset L n
  refine ⟨?_,?_,MeasurableSet.disjointed hm n,ha.mono (fun _ h => (hs h).1.1),
    hb.mono (fun _ h => (hs h).1.2),?_⟩
  · exact (hCZ (hi' n).1).1
  · exact (hCZ (hi' n).2).1
  intro t h
  obtain ⟨⟨h₁,h₂⟩,hne⟩ := hs h
  exact ⟨(hu t h₁).2.1,(hv t h₂).2.1,hne,(hu t h₁).2.2,(hv t h₂).2.2⟩

end RemovableSingularityLean.IntrinsicFlux
