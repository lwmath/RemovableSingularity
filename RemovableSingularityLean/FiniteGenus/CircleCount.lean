/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.CompactPaths
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting cut circles without hypotheses on the ends

§3. Only the components incident to one of the finitely many
cut circles are indexed. In each, retain a simultaneous nonseparating
family, then test its size on a compact connected subsurface.
-/

public section

open Set Topology

namespace RemovableSingularityLean.FiniteGenus

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

section

variable {N X ι κ : Type*} [TopologicalSpace N] [TopologicalSpace X]
    {S A : Set N} {e : ι → Circle × Band → X} {R : Set X}

/-- A component of the surface carries precisely its share of the
annuli and of the representatives of the cut complement. -/
private theorem handles_in_component [Finite ι] (hc : IsConnected A)
    {f : A → X} (hf : IsEmbedding f)
    (hcomp : ∀ x ∈ range f, connectedComponent x ⊆ range f)
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (p : ι → κ) (j : κ) (hp : ∀ i z, e i z ∈ range f ↔ p i = j)
    (hr : R.Finite)
    (hrep : let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
            ∀ x ∈ W, ∃ y ∈ R, y ∈ connectedComponentIn W x) :
    ∃ k, has_handle_system A k ∧ Nat.card {i // p i = j} + 1 ≤ k + (R ∩ range f).ncard := by
  let I := {i // p i = j}
  choose b hb hfb using fun i : I => lift_open_embedding hf (he i.val)
    (by rintro _ ⟨z, rfl⟩; exact (hp _ _).mpr i.property)
  have hdb : Pairwise fun i l => Disjoint (range (b i)) (range (b l)) := by
    intro i l hil
    apply disjoint_left.mpr
    rintro y ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.mp (hd (fun h => hil (Subtype.ext h))) (mem_range_self z)
      ⟨w, by rw [← hfb l, hw, hfb]⟩
  let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
  let V := (⋃ i, range fun z : Circle => b i (z, mid))ᶜ
  have heq : V = f ⁻¹' W := by
    ext x
    constructor
    · intro hx hn
      obtain ⟨i, z, hz⟩ := mem_iUnion.mp hn
      let l : I := ⟨i, (hp _ _).mp ⟨x, hz.symm⟩⟩
      exact hx (mem_iUnion.mpr ⟨l, z, hf.injective ((hfb l _).trans hz)⟩)
    · intro hx hn
      obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hn
      exact hx (mem_iUnion.mpr ⟨i.val, z, (hfb i _).symm⟩)
  rw [← image_preimage_eq_inter_range, ncard_image_of_injective _ hf.injective]
  apply handle_system_of_cut_annuli hc b hb hdb (hr.preimage hf.injective.injOn)
  intro _ x hx
  change x ∈ V at hx
  rw [heq] at hx
  let D := connectedComponentIn W (f x)
  have hD : D ⊆ range f :=
    (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn (show f x ∈ W from hx))).trans (hcomp _ (mem_range_self x))
  have hD' : IsPreconnected (f ⁻¹' D) := by
    apply hf.isInducing.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset hD]
    exact isPreconnected_connectedComponentIn
  obtain ⟨y, hy, hyD⟩ := hrep (f x) hx
  obtain ⟨z, rfl⟩ := hD hyD
  refine ⟨z, hy, hD'.subset_connectedComponentIn (mem_connectedComponentIn hx) ?_ hyD⟩
  change f ⁻¹' D ⊆ V
  rw [heq]
  exact preimage_mono (connectedComponentIn_subset _ _)

/-- Exhaustion by compact subsurfaces restricts to any one component.
The connected compact subsurface itself stays inside that component. -/
private theorem exhaustion_in_component {f : A → S}
    (hf : ∀ x : A, (f x).val = x.val)
    (hcomp : ∀ x ∈ range f, connectedComponent x ⊆ range f)
    (hex : ∀ K ⊆ S, IsCompact K → IsConnected K → ∃ C, compact_subsurface C S ∧ K ⊆ C)
    (K : Set N) (hK : K ⊆ A) (hc : IsCompact K) (hh : IsConnected K) :
    ∃ C, compact_subsurface C A ∧ K ⊆ C := by
  have ha : A ⊆ S := by
    intro x hx
    exact (show (f ⟨x, hx⟩).val = x from hf ⟨x, hx⟩) ▸ (f ⟨x, hx⟩).property
  obtain ⟨C, hC, hKC⟩ := hex K (hK.trans ha) hc hh
  refine ⟨C, ⟨?_, hC.2⟩, hKC⟩
  let g := inclusion hC.1
  have hg := (isConnected_iff_connectedSpace.mp hC.2.2.1)
  have hc' : IsConnected (range g) := isConnected_range (IsEmbedding.inclusion hC.1).continuous
  obtain ⟨x, hx⟩ := hh.nonempty
  have hx' : f ⟨x, hK hx⟩ ∈ range g :=
    ⟨⟨x, hKC hx⟩, Subtype.ext (hf ⟨x, hK hx⟩).symm⟩
  have hsub := (hc'.subset_connectedComponent hx').trans (hcomp _ (mem_range_self _))
  intro y hy
  obtain ⟨z, hz⟩ := hsub (mem_range_self ⟨y, hy⟩)
  have he : z.val = y := (hf z).symm.trans (congrArg Subtype.val hz)
  exact he ▸ z.property

omit [TopologicalSpace X] in
private theorem sum_component_counts [Fintype κ] {U : κ → Set X}
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hr : R.Finite) :
    ∑ i, (R ∩ U i).ncard ≤ R.ncard := by
  have he := ncard_iUnion_of_finite (s := fun i => R ∩ U i)
    (fun _ => hr.inter_of_left _) (fun _ _ h => (hd h).mono inter_subset_right inter_subset_right)
  rw [finsum_eq_sum_of_fintype] at he
  rw [← he]
  exact ncard_le_ncard (iUnion_subset fun _ => inter_subset_left) hr

end

variable {N ι κ : Type*} [TopologicalSpace N] {S : Set N}
    [T2Space N] [LocallyPathConnectedSpace S] [Finite ι] {g₀ : ℕ}
    {e : ι → Circle × Band → S} {R : Set S}

/-- Sum the cut estimates over the components incident to circles. -/
private theorem sum_incident_circles [Fintype κ] (hg : genus_sum_le S g₀)
    (hex : ∀ K ⊆ S, IsCompact K → IsConnected K → ∃ C, compact_subsurface C S ∧ K ⊆ C)
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hr : R.Finite)
    (hrep : let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
            ∀ x ∈ W, ∃ y ∈ R, y ∈ connectedComponentIn W x)
    (p : ι → κ) (U : κ → Set S)
    (shu : ∀ j, ∃ x, U j = connectedComponent x)
    (dis : Pairwise fun i j => Disjoint (U i) (U j))
    (part : ∀ j i z, e i z ∈ U j ↔ p i = j) :
    Nat.card ι + Fintype.card κ ≤ g₀ + R.ncard := by
  let A j := Subtype.val '' U j
  have ha (j) : A j ⊆ S := image_subset_iff.mpr (fun x _ => x.property)
  let f j := inclusion (ha j)
  have heq (j) : range (f j) = U j := by
    unfold f
    rw [range_inclusion]
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => (Subtype.ext h : y = x) ▸ hy,
      fun h => ⟨x, h, rfl⟩⟩
  have hcomp (j) : ∀ x ∈ range (f j), connectedComponent x ⊆ range (f j) := by
    obtain ⟨z, hz⟩ := shu j
    rw [heq, hz]
    exact fun _ hx => (connectedComponent_eq hx).symm.subset
  have hc (j) : IsConnected (A j) := by
    obtain ⟨z, hz⟩ := shu j
    unfold A
    rw [hz]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hdis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact disjoint_left.mp (dis h) hx ((Subtype.ext hxy : y = x) ▸ hy)
  have hopen (j) : IsOpenEmbedding (f j) := by
    refine ⟨IsEmbedding.inclusion (ha j), ?_⟩
    obtain ⟨x, hx⟩ := shu j
    rw [heq, hx]
    exact isOpen_connectedComponent
  have : ∀ j, LocallyPathConnectedSpace (A j) := fun j =>
    (hopen j).locallyPathConnectedSpace
  have hlocal (j) : ∃ k, has_handle_system (A j) k ∧
      Nat.card {i // p i = j} + 1 ≤ k + (R ∩ U j).ncard := by
    rw [← heq j]
    exact handles_in_component (hc j) (hopen j).toIsEmbedding (hcomp j) he hd p j
      (by rw [heq]; exact part j) hr hrep
  choose k hk hb using hlocal
  have hsum := sum_handles_le_of_exhaustion hg A ha hdis
    (fun j => exhaustion_in_component (f := f j) (fun _ => rfl) (hcomp j) hex) k hk
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    at hle
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv p), Nat.card_sigma]
  exact hle.trans (Nat.add_le_add hsum (sum_component_counts dis hr))

/-- The cut bound using a finite representative set. The only
exhaustion requirement is containment of compact connected sets. -/
theorem circle_count_of_representatives (hg : genus_sum_le S g₀)
    (hex : ∀ K ⊆ S, IsCompact K → IsConnected K → ∃ C, compact_subsurface C S ∧ K ⊆ C)
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hr : R.Finite)
    (hrep : let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
            ∀ x ∈ W, ∃ y ∈ R, y ∈ connectedComponentIn W x) :
    Nat.card ι ≤ g₀ + R.ncard := by
  classical
  let c i := connectedComponent (e i (1, mid))
  let p : ι → range c := fun i => ⟨c i, mem_range_self i⟩
  let U : range c → Set S := Subtype.val
  have shu (j) : ∃ x, U j = connectedComponent x := by
    obtain ⟨i, hi⟩ := j.property
    exact ⟨e i (1, mid), hi.symm⟩
  have dis : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j h
    obtain ⟨x, hx⟩ := shu i
    obtain ⟨y, hy⟩ := shu j
    rw [hx, hy]
    exact connectedComponent_disjoint (fun heq =>
      h (Subtype.ext (hx.trans (heq.trans hy.symm))))
  have : PreconnectedSpace Band := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have part (j i z) : e i z ∈ U j ↔ p i = j := by
    have hz : e i z ∈ c i :=
      (isPreconnected_range (he i).continuous).subset_connectedComponent
        (mem_range_self _) (mem_range_self z)
    constructor
    · intro h
      exact Subtype.ext (Classical.byContradiction fun hne =>
        disjoint_left.mp (dis (show p i ≠ j from fun a => hne (congrArg Subtype.val a))) hz h)
    · rintro rfl
      exact hz
  let _ := Fintype.ofFinite (range c)
  exact (Nat.le_add_right _ _).trans (sum_incident_circles hg hex he hd hr hrep p U shu dis part)

/-- §3. Count the circles in terms of the number of pieces
of their complement. No assumptions on the other components or the
number of ends of S are needed. -/
theorem circle_count_of_pieces (hg : genus_sum_le S g₀)
    (hex : ∀ K ⊆ S, IsCompact K → IsConnected K → ∃ C, compact_subsurface C S ∧ K ⊆ C)
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    {b : ℕ} (hpieces : let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
                       (connectedComponentIn W '' W).Finite ∧
                         (connectedComponentIn W '' W).ncard ≤ b) :
    Nat.card ι ≤ g₀ + b := by
  let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
  let F := connectedComponentIn W '' W
  choose r hr heq using fun v : F => v.property
  have hf : F.Finite := hpieces.1
  have : Finite F := hf
  have hrep : ∀ x ∈ W, ∃ y ∈ range r, y ∈ connectedComponentIn W x := by
    intro x hx
    let j : F := ⟨_, x, hx, rfl⟩
    refine ⟨r j, mem_range_self _, ?_⟩
    change r j ∈ j.val
    rw [← heq j]
    exact mem_connectedComponentIn (hr j)
  exact (circle_count_of_representatives hg hex he hd (finite_range r) hrep).trans
    (Nat.add_le_add_left (show (range r).ncard ≤ b from
      (show (range r).ncard ≤ Nat.card F by
        simpa only [image_univ, ncard_univ] using
          ncard_image_le (f := r) (finite_univ (α := F))).trans ((Nat.card_coe_set_eq F).le.trans hpieces.2)) _)

end RemovableSingularityLean.FiniteGenus
