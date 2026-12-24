/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
public import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Reaching a prescribed displacement along a finite family of arcs

§5. Stop on the current arc when the remaining displacement
reaches at most its right endpoint. Otherwise pass to the next arc
at coordinate zero. A lower bound for the positive lengths on this
level makes the induction finite even on a closed component.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set

/-- A displacement which may start at the initial end of the first arc
and may finish at the terminal end of the last arc. -/
@[expose] def FluxShiftReach {ι : Type} (L : ι → ℝ) (R : ι → ι → Prop) (t : ℝ)
    (p : List ι) (i j : ι) (x y : ℝ) : Prop :=
  p.head? = some i ∧ p.getLast? = some j ∧ p.IsChain R ∧
    (∀ k ∈ p, 0 < L k) ∧ x ∈ Ico 0 (L i) ∧ y ∈ Ioc 0 (L j) ∧
    x + t = ((p.map L).sum - L j) + y

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop} {γ : ι → ℝ → E3}

private theorem flux_shift_reach_bound {δ : ℝ} (hmin : ∀ i, 0 < L i → δ ≤ L i)
    (hγ : ∀ i u v, 0 ≤ u → u ≤ v → v ≤ L i → dist (γ i u) (γ i v) ≤ v-u)
    (n : ℕ) {i : ι} {x t : ℝ} (hx : x ∈ Ico 0 (L i)) (hp : 0 < x+t)
    (hn : x+t ≤ n*δ)
    (hnext : ∀ j, 0 < L j → dist (γ i x) (γ j (L j)) ≤ t →
      ∃ k, R j k ∧ 0 < L k ∧ γ j (L j) = γ k 0) :
    ∃ p j y, FluxShiftReach L R t p i j x y := by
  induction n generalizing i x t with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact (hp.not_ge hn).elim
  | succ n ih =>
    have hi := hx.1.trans_lt hx.2
    by_cases h : x+t ≤ L i
    · exact ⟨[i],i,x+t,rfl,rfl,List.isChain_singleton _,by simpa using hi,hx,⟨hp,h⟩,by simp⟩
    have hdist := hγ i x (L i) hx.1 hx.2.le le_rfl
    obtain ⟨k,hik,hk,he⟩ := hnext i hi (by linarith only [hdist,h])
    let u := x+t-L i
    have hu : 0 < u := sub_pos.mpr (lt_of_not_ge h)
    have hnu : u ≤ n*δ := by
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      exact sub_le_iff_le_add.mpr (hn.trans (add_le_add_right (hmin i hi) _))
    have hstep (j) (hj : 0 < L j) (hd : dist (γ k 0) (γ j (L j)) ≤ u) :
        ∃ m, R j m ∧ 0 < L m ∧ γ j (L j) = γ m 0 := by
      apply hnext j hj
      refine (dist_triangle _ (γ i (L i)) _).trans ?_
      rw [he] at hdist ⊢
      unfold u at hd
      linarith only [hdist,hd]
    obtain ⟨p,j,y,hhead,hlast,hchain,hpos,_,hy,hsum⟩ :=
      ih (i := k) (x := 0) (t := u) ⟨le_rfl,hk⟩ (by rwa [zero_add]) (by rwa [zero_add]) hstep
    obtain ⟨q,rfl⟩ := List.head?_eq_some_iff.mp hhead
    refine ⟨i::k::q,j,y,rfl,List.getLast?_cons_cons.trans hlast,
      List.isChain_cons_cons.mpr ⟨hik,hchain⟩,List.forall_mem_cons.mpr ⟨hi,hpos⟩,hx,hy,?_⟩
    rw [List.map_cons,List.sum_cons]
    unfold u at hsum
    linarith only [hsum]

theorem flux_shift_reach (hfin : {i | 0 < L i}.Finite)
    (hγ : ∀ i u v, 0 ≤ u → u ≤ v → v ≤ L i → dist (γ i u) (γ i v) ≤ v-u)
    {t x : ℝ} {i : ι} (ht : 0 ≤ t) (hx : x ∈ Ioo 0 (L i))
    (hnext : ∀ j, 0 < L j → dist (γ i x) (γ j (L j)) ≤ t →
      ∃ k, R j k ∧ 0 < L k ∧ γ j (L j) = γ k 0) :
    ∃ p j y, FluxShiftReach L R t p i j x y := by
  obtain ⟨m,hm,hmin⟩ := Set.exists_min_image _ L hfin ⟨i,hx.1.trans hx.2⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((x+t) / L m)
  exact flux_shift_reach_bound hmin hγ n (Ioo_subset_Ico_self hx) (add_pos_of_pos_of_nonneg hx.1 ht)
    ((div_lt_iff₀ (show 0 < L m from hm)).mp hn).le hnext

end RemovableSingularityLean.IntrinsicFlux
