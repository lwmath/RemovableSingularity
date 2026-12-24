/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.Subsurfaces
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Disconnected compact subsurfaces in the finite genus hypothesis

§1. Flatten a finite disjoint family of compact subsurfaces into its
connected components, retaining one genus budget for the entire family.
Empty members are allowed. The genus on a component is the maximal cut
genus, with no global assumption on the number of components of the surface.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Set Topology

variable {N : Type*} [TopologicalSpace N] [T2Space N] {S : Set N} {g₀ : ℕ}

private theorem genus_piece_family {n : ℕ} {D : Fin n → Set N}
    (hD : ∀ i, D i ⊆ S ∧ IsCompact (D i) ∧ Nonempty (ChartedSpace (EuclideanHalfSpace 2) (D i)))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) :
    let F := fun a : (Σ i, ConnectedComponents (D i)) => cut_piece (D a.1) a.2
    (∀ a, compact_subsurface (F a) S) ∧ Pairwise fun a b => Disjoint (F a) (F b) := by
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe j
    change compact_subsurface (cut_piece (D i) _) S
    rw [cut_piece,connectedComponents_preimage_singleton]
    exact compact_subsurface_of_component (hD i).1 (hD i).2.1 (hD i).2.2 x
  · rintro ⟨i,a⟩ ⟨j,b⟩ hne
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (hd hn) x.property (he ▸ y.property)
    subst j
    have he' : y = x := Subtype.ext he
    subst y
    have hab : a = b := (mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy)
    exact hne (by rw [hab])

/-- The same bound works when the members themselves may be disconnected.
The inner sum runs over the components of each compact member and the outer
sum runs over the entire disjoint family. -/
theorem genus_sum_le_iff_compact_families :
    genus_sum_le S g₀ ↔
      ∀ (n : ℕ) (D : Fin n → Set N),
        (∀ i, D i ⊆ S ∧ IsCompact (D i) ∧ Nonempty (ChartedSpace (EuclideanHalfSpace 2) (D i))) →
        Pairwise (fun i j => Disjoint (D i) (D j)) →
        ∃ (_ : ∀ i, Fintype (ConnectedComponents (D i))) (g : ∀ i, ConnectedComponents (D i) → ℕ),
          (∀ i j, is_cut_genus (cut_piece (D i) j) (g i j)) ∧ ∑ i, ∑ j, g i j ≤ g₀ := by
  classical
  constructor
  · intro h n D hD hd
    have hf (i) : Finite (ConnectedComponents (D i)) := by
      let : ChartedSpace (EuclideanHalfSpace 2) (D i) := (hD i).2.2.some
      have : LocallyConnectedSpace (D i) :=
        ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) (D i)
      have : CompactSpace (D i) := isCompact_iff_compactSpace.mp (hD i).2.1
      infer_instance
    let ft : ∀ i, Fintype (ConnectedComponents (D i)) := fun i => Fintype.ofFinite _
    obtain ⟨hC,hdis⟩ := genus_piece_family hD hd
    choose g hg using fun a => (h.exists_cut_genus (hC a)).exists
    refine ⟨ft,fun i j => g ⟨i,j⟩,fun i j => hg ⟨i,j⟩,?_⟩
    rw [← Fintype.sum_sigma]
    exact h.sum_le _ g hC hdis (fun a => (hg a).1)
  · intro h n D k hD hd hk
    obtain ⟨ft,g,hg,hsum⟩ := h n D
      (fun i => ⟨(hD i).1,(hD i).2.1,(hD i).2.2.2.2⟩) hd
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
    have : ConnectedSpace (D i) := isConnected_iff_connectedSpace.mp (hD i).2.2.1
    let x : D i := Classical.choice inferInstance
    have he : cut_piece (D i) (ConnectedComponents.mk x) = D i := by
      rw [cut_piece,connectedComponents_preimage_singleton,
        PreconnectedSpace.connectedComponent_eq_univ,image_univ,Subtype.range_coe]
    have hi := hg i (ConnectedComponents.mk x)
    rw [he] at hi
    exact (hi.2 _ (hk i)).trans (Finset.single_le_sum (f := g i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

end RemovableSingularityLean.FiniteGenus
