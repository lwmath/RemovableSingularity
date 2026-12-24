/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPacking
import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.PairwiseChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite intrinsic cover for the curvature weight

§5. The positive lower bound for the radius gives
finite packing on the compact window. When two balls meet, the
intrinsic Lipschitz bound makes either radius at most twice the other.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set OneSidedCurvature

local notation "E" => ENNReal.ofReal

theorem flux_weight_select {S K : Set E3} {s : E3 → ℝ} {m : ℝ}
    (hs : embedded_surface S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hm : 0 < m) (hmin : ∀ x ∈ K, m ≤ s x)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, edist (s x) (s y) ≤ intrinsicEDist S x y) :
    let r := fun x => s x / 1048576
    ∃ P : Finset E3, (↑P : Set E3) ⊆ K ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (r p + r q) ≤ intrinsicEDist S p q) ∧
      ∀ x ∈ K, ∃ p ∈ P, intrinsicEDist S p x < E (3 * r p) := by
  intro r
  let F : Set (Set E3) := {P | P ⊆ K ∧
    P.Pairwise fun p q => E (r p + r q) ≤ intrinsicEDist S p q}
  obtain ⟨P, hP, hmax⟩ := zorn_subset F (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset (fun _ h => (hc h).1), ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
    exact hch.pairwise_sUnion.mpr fun _ h => (hc h).2)
  have ht : 0 < m / 1048576 := by positivity
  have hlow (x) (hx : x ∈ K) : m / 1048576 ≤ r x :=
    div_le_div_of_nonneg_right (hmin x hx) (by positivity)
  have hfin : P.Finite := by
    refine mass_packing hs hK hKS hP.1 (add_pos ht ht) ?_
    intro p hp q hq hne
    exact (ENNReal.ofReal_le_ofReal
      (add_le_add (hlow p (hP.1 hp)) (hlow q (hP.1 hq)))).trans (hP.2 hp hq hne)
  refine ⟨hfin.toFinset, ?_⟩
  simp only [Finite.coe_toFinset, Finite.mem_toFinset]
  refine ⟨hP.1, fun _ hp _ hq => hP.2 hp hq, ?_⟩
  intro x hx
  obtain ⟨p, hp, hxp⟩ : ∃ p ∈ P, intrinsicEDist S x p < E (r x + r p) := by
    by_contra! hno
    have hins : insert x P ∈ F := by
      refine ⟨insert_subset hx hP.1, hP.2.insert ?_⟩
      intro p hp _
      refine ⟨hno p hp, ?_⟩
      rw [add_comm, intrinsicEDist_comm]
      exact hno p hp
    have hz := hno x (hmax hins (subset_insert x P) (mem_insert x P))
    rw [intrinsicEDist_self (hKS hx)] at hz
    have hpos := ht.trans_le (hlow x hx)
    exact (ENNReal.ofReal_pos.mpr (add_pos hpos hpos)).not_ge hz
  have hd := (hlip x hx p (hP.1 hp)).trans_lt hxp
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at hd
  refine ⟨p, hp, (intrinsicEDist_comm S p x).trans_lt (hxp.trans_le ?_)⟩
  apply ENNReal.ofReal_le_ofReal
  have hd' := (le_abs_self _).trans hd.le
  unfold r at hd' ⊢
  linarith only [hd', hm, hmin p (hP.1 hp)]

end RemovableSingularityLean.IntrinsicFlux
