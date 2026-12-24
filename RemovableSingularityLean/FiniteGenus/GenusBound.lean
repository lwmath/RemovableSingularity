/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Genus
public import RemovableSingularityLean.FiniteGenus.Annuli
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Using the genus hypothesis for the cut circles

§3. Given compact connected subsurfaces carrying the disjoint annuli
and representatives of the cut pieces, restore a connecting family in each.
The remaining annuli give witnesses in the original genus definition.
The existence of compact subsurfaces carrying the required paths is separate.
-/

public section

open Set

namespace RemovableSingularityLean.FiniteGenus

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

variable {N : Type*} [TopologicalSpace N] {S C : Set N} {g₀ : ℕ}

/-- The retained annuli on a connected compact core witness a lower
bound for its cut genus in the precise sense of `has_handle_system`. -/
theorem handle_system_of_cut_annuli {ι : Type*} [Finite ι] (hc : IsConnected C)
    (e : ι → Circle × Band → C)
    (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    {R : Set C} (hr : R.Finite)
    (hrep : let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
            ∀ x ∈ W, ∃ y ∈ R, y ∈ connectedComponentIn W x) :
    ∃ k, has_handle_system C k ∧ Nat.card ι + 1 ≤ k + R.ncard := by
  classical
  have : ConnectedSpace C := isConnected_iff_connectedSpace.mp hc
  obtain ⟨J, hj, hjr, hconn⟩ := nonseparating_core_family he hd hr hrep
  let _ := Fintype.ofFinite (↥(Jᶜ : Set ι))
  let σ := (Fintype.equivFin (↥(Jᶜ : Set ι))).symm
  refine ⟨Fintype.card (↥(Jᶜ : Set ι)), ⟨fun i => e (σ i), fun i => he (σ i), ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact hd (fun h => hij (σ.injective (Subtype.ext h)))
  · have heq : (⋃ i, range fun z : Circle => e (σ i) (z, mid)) =
        ⋃ i ∈ Jᶜ, range fun z : Circle => e i (z, mid) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion₂.mpr ⟨σ i, (σ i).property, hi⟩
      · intro hx
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨j, hj'⟩ := σ.surjective ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨j, by rw [hj']; exact hx⟩
    rw [heq]
    exact hconn
  · have heq := ncard_add_ncard_compl J
    have hfin : (Jᶜ : Set ι).Finite := toFinite _
    rw [ncard_eq_toFinset_card _ hfin, hfin.card_toFinset] at heq
    omega

/-- The cycle rank bound for all the compact cores at once, allowing
arbitrarily many ends outside them. In the cut graph, R counts the pieces,
d the circles, and the index j the connected cores. -/
theorem cut_circles_le_genus_and_pieces (hg : genus_sum_le S g₀)
    {κ : Type*} [Fintype κ] {C : κ → Set N}
    (hc : ∀ j, compact_subsurface (C j) S) (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (d : κ → ℕ) (e : ∀ j, Fin (d j) → Circle × Band → C j)
    (he : ∀ j i, Topology.IsOpenEmbedding (e j i))
    (hd : ∀ j, Pairwise fun i k => Disjoint (range (e j i)) (range (e j k)))
    (R : ∀ j, Set (C j)) (hr : ∀ j, (R j).Finite)
    (hrep : ∀ j, let W := (⋃ i, range fun z : Circle => e j i (z, mid))ᶜ
                 ∀ x ∈ W, ∃ y ∈ R j, y ∈ connectedComponentIn W x) :
    (∑ j, d j) + Fintype.card κ ≤ g₀ + ∑ j, (R j).ncard := by
  choose k hk hb using fun j =>
    handle_system_of_cut_annuli (hc j).2.2.1 (e j) (he j) (hd j) (hr j) (hrep j)
  have h₀ := hg.sum_le C k hc hdis hk
  have hle : (∑ j, (d j + 1)) ≤ ∑ j, (k j + (R j).ncard) :=
    Finset.sum_le_sum fun j _ => by simpa only [Nat.card_fin] using hb j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    at hle
  exact hle.trans (Nat.add_le_add_right h₀ _)

end RemovableSingularityLean.FiniteGenus
