/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Data.Nat.Find

/-!
# Finite genus near the puncture

§1 bounds the sum over every finite disjoint family.
For a connected compact orientable surface the cut description counts a maximal
system of two-sided circles whose simultaneous removal leaves it connected.
Here each circle comes with an open annular neighborhood.

The equivalence below passes between all realized sizes and their maxima. Identifying
these maxima with the genus in the Euler characteristic formula still requires
surface classification. Local two-sidedness in the punctured chart is also a separate
geometric obligation. We make no identification with nonorientable genus.
-/

public section

namespace RemovableSingularityLean

variable {N : Type*} [TopologicalSpace N]

/-- A compact connected subsurface of `S`, possibly with boundary. Both `C` and
`S` carry the topology induced from the same ambient space. -/
@[expose] def compact_subsurface (C S : Set N) : Prop :=
  C ⊆ S ∧ IsCompact C ∧ IsConnected C ∧ T2Space C ∧
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) C)

/-- A collection of `k` disjoint annuli in `C` whose core circles are
simultaneously nonseparating. -/
@[expose] def has_handle_system (C : Set N) (k : ℕ) : Prop :=
  ∃ A : Fin k → Circle × Set.Ioo (-1 : ℝ) 1 → C,
    (∀ i, Topology.IsOpenEmbedding (A i)) ∧
    Pairwise (fun i j => Disjoint (Set.range (A i)) (Set.range (A j))) ∧
    IsConnected (⋃ i, Set.range (fun z : Circle =>
      A i (z, ⟨0, neg_one_lt_zero, zero_lt_one⟩)))ᶜ

/-- The largest realized size of a nonseparating system. -/
@[expose] def is_cut_genus (C : Set N) (g : ℕ) : Prop :=
  has_handle_system C g ∧ ∀ k, has_handle_system C k → k ≤ g

/-- One bound for the sum over every finite disjoint family in `S`.
The summands range independently over all realized cut systems. -/
@[expose] def genus_sum_le (S : Set N) (g₀ : ℕ) : Prop :=
  ∀ (n : ℕ) (C : Fin n → Set N) (k : Fin n → ℕ),
    (∀ i, compact_subsurface (C i) S) → Pairwise (fun i j => Disjoint (C i) (C j)) →
    (∀ i, has_handle_system (C i) (k i)) → (∑ i, k i) ≤ g₀

/-- Uniform finite genus in the cut description. In `topthm` this is applied
to the intersection with a punctured neighborhood, allowing arbitrary ends. -/
@[expose] def finite_genus (S : Set N) : Prop := ∃ g₀ : ℕ, genus_sum_le S g₀

variable {S S' C : Set N} {g₀ : ℕ}

theorem compact_subsurface.mono (h : compact_subsurface C S) (hsub : S ⊆ S') :
    compact_subsurface C S' :=
  ⟨h.1.trans hsub, h.2⟩

theorem finite_genus.mono (h : finite_genus S) (hsub : S' ⊆ S) : finite_genus S' := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun n F k hF => hg n F k (fun i => (hF i).mono hsub)⟩

theorem has_handle_system_zero (h : IsConnected C) : has_handle_system C 0 := by
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp h
  refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i, ?_⟩
  rw [Set.iUnion_of_empty, Set.compl_empty]
  exact isConnected_univ

theorem is_cut_genus.unique {k l : ℕ} (hk : is_cut_genus C k) (hl : is_cut_genus C l) :
    k = l :=
  le_antisymm (hl.2 k hk.1) (hk.2 l hl.1)

/-- Apply the uniform bound to an arbitrary finite index type, for example
the connected components of the compact surfaces glued in §3. -/
theorem genus_sum_le.sum_le (h : genus_sum_le S g₀)
    {ι : Type*} [Fintype ι] (F : ι → Set N) (k : ι → ℕ)
    (hF : ∀ i, compact_subsurface (F i) S) (hd : Pairwise fun i j => Disjoint (F i) (F j))
    (hk : ∀ i, has_handle_system (F i) (k i)) :
    (∑ i, k i) ≤ g₀ := by
  let e := (Fintype.equivFin ι).symm
  rw [← Equiv.sum_comp e k]
  exact h _ (F ∘ e) (k ∘ e) (fun i => hF (e i))
    (fun _ _ hij => hd (e.injective.ne hij)) (fun i => hk (e i))

theorem genus_sum_le.single (h : genus_sum_le S g₀) (hC : compact_subsurface C S)
    {k : ℕ} (hk : has_handle_system C k) : k ≤ g₀ := by
  have hd : Pairwise (fun _ _ : Fin 1 => Disjoint C C) :=
    fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
  simpa only [Fin.sum_univ_one] using h 1 (fun _ => C) (fun _ => k)
    (fun _ => hC) hd (fun _ => hk)

/-- A bound on the realized sizes suffices for attainment on each connected
compact subsurface, even when the ambient surface is noncompact. -/
theorem genus_sum_le.exists_cut_genus (h : genus_sum_le S g₀)
    (hC : compact_subsurface C S) : ∃! k, is_cut_genus C k := by
  classical
  let g := Nat.findGreatest (has_handle_system C) g₀
  have hg : is_cut_genus C g := by
    refine ⟨Nat.findGreatest_spec (Nat.zero_le g₀) (has_handle_system_zero hC.2.2.1), ?_⟩
    intro k hk
    exact Nat.le_findGreatest (h.single hC hk) hk
  exact ⟨g, hg, fun _ hk => hk.unique hg⟩

/-- The uniform bound using all cut systems is equivalent to the formulation
using an attained maximum on each member of each family. -/
theorem genus_sum_le_iff_maxima :
    genus_sum_le S g₀ ↔
      ∀ (n : ℕ) (F : Fin n → Set N), (∀ i, compact_subsurface (F i) S) →
        Pairwise (fun i j => Disjoint (F i) (F j)) →
        ∃ g : Fin n → ℕ, (∀ i, is_cut_genus (F i) (g i)) ∧ (∑ i, g i) ≤ g₀ := by
  constructor
  · intro h n F hF hd
    choose g hg using fun i => (h.exists_cut_genus (hF i)).exists
    exact ⟨g, hg, h n F g hF hd (fun i => (hg i).1)⟩
  · intro h n F k hF hd hk
    obtain ⟨g, hg, hsum⟩ := h n F hF hd
    exact (Finset.sum_le_sum (fun i _ => (hg i).2 (k i) (hk i))).trans hsum

end RemovableSingularityLean

end
