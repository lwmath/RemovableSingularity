/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Data.List.Chain
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Oriented arclength walks on a level

§5. The list records successive arcs, with repetitions
allowed. Interior endpoints and positive lengths distinguish paths
that traverse different numbers of laps.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set

/-- A walk of signed displacement t along the indicated sequence of arcs. -/
@[expose] def FluxShiftWalk {ι : Type} (L : ι → ℝ) (R : ι → ι → Prop) (t : ℝ)
    (p : List ι) (i j : ι) (x y : ℝ) : Prop :=
  p.head? = some i ∧ p.getLast? = some j ∧ p.IsChain R ∧
    (∀ k ∈ p, 0 < L k) ∧ x ∈ Ioo 0 (L i) ∧ y ∈ Ioo 0 (L j) ∧
    x + t = ((p.map L).sum - L j) + y


variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop} {t : ℝ} {p q : List ι}
    {i i' j j' : ι} {x x' y y' : ℝ}

private theorem flux_shift_chain_prefix
    (h₁ : ∀ i j k, R i j → R i k → j = k) (hp : p.IsChain R) (hq : q.IsChain R)
    (he : p.head? = q.head?) : p <+: q ∨ q <+: p := by
  induction p generalizing q with
  | nil => exact Or.inl List.nil_prefix
  | cons i p ih =>
    cases q with
    | nil => exact Or.inr List.nil_prefix
    | cons j q =>
      have hij : i = j := Option.some.inj he
      subst j
      rw [List.cons_prefix_cons,List.cons_prefix_cons]
      cases p with
      | nil => exact Or.inl ⟨rfl,List.nil_prefix⟩
      | cons a p =>
        cases q with
        | nil => exact Or.inr ⟨rfl,List.nil_prefix⟩
        | cons b q =>
          obtain ⟨ha,hp'⟩ := List.isChain_cons_cons.mp hp
          obtain ⟨hb,hq'⟩ := List.isChain_cons_cons.mp hq
          have hab : a = b := h₁ i a b ha hb
          exact (ih hp' hq' (congrArg some hab)).imp (fun h => ⟨rfl,h⟩) (fun h => ⟨rfl,h⟩)

private theorem flux_shift_prefix_eq (hp : FluxShiftWalk L R t p i j x y)
    (hq : FluxShiftWalk L R t q i j' x y') (hpq : p <+: q) : p = q := by
  obtain ⟨r,rfl⟩ := hpq
  by_cases hr : r = []
  · rw [hr,List.append_nil]
  obtain ⟨_,_,_,_,_,hy,he⟩ := hp
  obtain ⟨_,hlast,_,hpos,_,hy',he'⟩ := hq
  rw [List.getLast?_append_of_ne_nil p hr] at hlast
  have hsum : L j' ≤ (r.map L).sum := by
    refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨j',List.mem_of_getLast? hlast,rfl⟩)
    intro z hz
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    exact (hpos k (List.mem_append_right p hk)).le
  rw [List.map_append,List.sum_append] at he'
  linarith only [he,he',hy.2,hy'.1,hsum]

theorem flux_shift_walk_forward (h₁ : ∀ i j k, R i j → R i k → j = k)
    (hp : FluxShiftWalk L R t p i j x y) (hq : FluxShiftWalk L R t q i j' x y') :
    p = q ∧ j = j' ∧ y = y' := by
  have he : p = q := by
    rcases flux_shift_chain_prefix h₁ hp.2.2.1 hq.2.2.1 (hp.1.trans hq.1.symm) with h|h
    · exact flux_shift_prefix_eq hp hq h
    · exact (flux_shift_prefix_eq hq hp h).symm
  subst q
  have hj : j = j' := Option.some.inj (hp.2.1.symm.trans hq.2.1)
  subst j'
  exact ⟨rfl,rfl,add_left_cancel (hp.2.2.2.2.2.2.symm.trans hq.2.2.2.2.2.2)⟩

theorem flux_shift_walk_reverse (hp : FluxShiftWalk L R t p i j x y) :
    FluxShiftWalk L (fun i j => R j i) t p.reverse j i (L j - y) (L i - x) := by
  obtain ⟨hi,hj,hc,hL,hx,hy,he⟩ := hp
  refine ⟨List.head?_reverse.trans hj,List.getLast?_reverse.trans hi,
    List.isChain_reverse.mpr hc,fun k hk => hL k (List.mem_reverse.mp hk),
    ⟨sub_pos.mpr hy.2,sub_lt_self _ hy.1⟩,⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩,?_⟩
  rw [List.map_reverse,List.sum_reverse]
  linarith only [he]

theorem flux_shift_walk_backward (h₂ : ∀ i j k, R i k → R j k → i = j)
    (hp : FluxShiftWalk L R t p i j x y) (hq : FluxShiftWalk L R t q i' j x' y) :
    p = q ∧ i = i' ∧ x = x' := by
  obtain ⟨he,hi,hx⟩ := flux_shift_walk_forward (R := fun i j => R j i)
    (fun i j k => h₂ j k i) (flux_shift_walk_reverse hp) (flux_shift_walk_reverse hq)
  subst i'
  exact ⟨List.reverse_inj.mp he,rfl,by linarith only [hx]⟩

end RemovableSingularityLean.IntrinsicFlux
