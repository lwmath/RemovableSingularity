/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalk
public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
import Mathlib.Tactic.Linarith

/-!
# Distance along a finite sequence of arcs

§5. Adjacent arcs agree at the common endpoint. Subdividing
there bounds the displacement by the sum of the lengths traversed,
including the two partial arcs at the ends of the walk.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop} {γ : ι → ℝ → E3}
    {p : List ι} {i j : ι} {x y t : ℝ}

private theorem flux_shift_chain_distance
    (hd : ∀ i, ∀ u v, 0 ≤ u → u ≤ v → v ≤ L i → dist (γ i u) (γ i v) ≤ v-u)
    (he : ∀ i j, R i j → γ i (L i) = γ j 0)
    (hi : p.head? = some i) (hj : p.getLast? = some j) (hc : p.IsChain R)
    (hL : ∀ k ∈ p, 0 < L k) (hx : x ∈ Icc 0 (L i)) (hy : y ∈ Icc 0 (L j))
    (hxy : p = [i] → x ≤ y) :
    dist (γ i x) (γ j y) ≤ ((p.map L).sum - L j) + y - x := by
  induction p generalizing i x with
  | nil => simp at hi
  | cons k p ih =>
    have hki : k = i := Option.some.inj hi
    subst k
    cases p with
    | nil =>
      have hij : i = j := Option.some.inj hj
      subst j
      simpa using hd i x y hx.1 (hxy rfl) hy.2
    | cons k p =>
      rw [List.getLast?_cons_cons] at hj
      obtain ⟨hik,hc'⟩ := List.isChain_cons_cons.mp hc
      have hk : 0 ∈ Icc 0 (L k) := ⟨le_rfl,(hL k (by simp)).le⟩
      have ht := ih (i := k) rfl hj hc' (fun a ha => hL a (List.mem_cons_of_mem _ ha))
        hk (fun _ => hy.1)
      refine (dist_triangle _ (γ i (L i)) _).trans ?_
      rw [he i k hik,List.map_cons,List.sum_cons]
      have hfirst := hd i x (L i) hx.1 hx.2 le_rfl
      rw [he i k hik] at hfirst
      linarith only [hfirst,ht]

theorem flux_shift_distance
    (hd : ∀ i, ∀ u v, 0 ≤ u → u ≤ v → v ≤ L i → dist (γ i u) (γ i v) ≤ v-u)
    (he : ∀ i j, R i j → γ i (L i) = γ j 0)
    (ht : 0 ≤ t) (hp : FluxShiftWalk L R t p i j x y) :
    dist (γ i x) (γ j y) ≤ t := by
  obtain ⟨hi,hj,hc,hL,hx,hy,hs⟩ := hp
  have hxy : p = [i] → x ≤ y := by
    rintro rfl
    have hij : i = j := Option.some.inj hj
    subst j
    simp at hs
    exact (le_add_of_nonneg_right ht).trans_eq hs
  refine (flux_shift_chain_distance hd he hi hj hc hL (Ioo_subset_Icc_self hx)
    (Ioo_subset_Icc_self hy) hxy).trans_eq ?_
  rw [← hs,add_sub_cancel_left]

end RemovableSingularityLean.IntrinsicFlux
