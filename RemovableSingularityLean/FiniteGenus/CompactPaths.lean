/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.GenusBound
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Compact paths and two-sided circles

§3. A finite path construction in the complement of the retained
cores gives a compact connected set meeting the two sides of each circle.
Containment of these paths and thin collars in a connected compact
subsurface lets us test the cut genus there.
-/

public section

open Set Topology

namespace RemovableSingularityLean.FiniteGenus

variable {X ι : Type*} [TopologicalSpace X]

/-- Inside a path connected piece, join finitely many marked points
by a compact connected set, even if the piece itself is noncompact. -/
theorem compact_paths_through_finite [Finite ι] {W : Set X} (hw : IsPathConnected W)
    (u : ι → X) (hu : ∀ i, u i ∈ W) :
    ∃ H ⊆ W, IsCompact H ∧ IsConnected H ∧ ∀ i, u i ∈ H := by
  obtain ⟨x, hx, h⟩ := hw
  let v : Option ι → X := fun j => j.elim x u
  have hv : ∀ j, v j ∈ W := by
    rintro (_ | i)
    · exact hx
    · exact hu i
  let γ := fun j => (h (hv j)).somePath
  have ha (j) : x ∈ range (γ j) := ⟨0, (γ j).source⟩
  refine ⟨⋃ j, range (γ j), ?_, isCompact_iUnion (fun j => isCompact_range (γ j).continuous),
    ⟨⟨x, mem_iUnion.mpr ⟨none, ha _⟩⟩, isPreconnected_iUnion ⟨x, mem_iInter.mpr ha⟩
      (fun j => isPreconnected_range (γ j).continuous)⟩, ?_⟩
  · intro y hy
    obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hy
    exact (h (hv j)).somePath_mem t
  · exact fun i => mem_iUnion.mpr ⟨some i, 1, (γ (some i)).target⟩

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

variable {e : ι → Circle × Band → X}

/-- A point strictly to either side belongs to the complement of all
cores, using the disjointness of the annuli. -/
private theorem side_mem_complement (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (i : ι) (z : Circle) {t : Band} (ht : t ≠ mid) :
    e i (z, t) ∈ (⋃ j, range fun w : Circle => e j (w, mid))ᶜ := by
  intro h
  obtain ⟨j, w, hw⟩ := mem_iUnion.mp h
  by_cases hij : i = j
  · subst j
    exact ht (congrArg Prod.snd ((he i).injective hw).symm)
  exact disjoint_left.mp (hd hij) (show e i (z, t) ∈ range (e i) from ⟨_, rfl⟩)
    ⟨(w, mid), hw⟩

/-- Only two marked points per retained annulus are needed. -/
theorem compact_paths_between_sides [Finite ι] (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hw : IsPathConnected (⋃ i, range fun z : Circle => e i (z, mid))ᶜ) :
    ∃ H ⊆ (⋃ i, range fun z : Circle => e i (z, mid))ᶜ,
      IsCompact H ∧ IsConnected H ∧
      (∀ i, (H ∩ e i '' (univ ×ˢ Iio mid)).Nonempty) ∧
      ∀ i, (H ∩ e i '' (univ ×ˢ Ioi mid)).Nonempty := by
  obtain ⟨l, hl⟩ := exists_lt mid
  obtain ⟨r, hr⟩ := exists_gt mid
  let u := fun j : ι × Bool => e j.1 (1, if j.2 then r else l)
  have hu (j : ι × Bool) : u j ∈ (⋃ i, range fun z : Circle => e i (z, mid))ᶜ := by
    refine side_mem_complement he hd j.1 1 ?_
    split
    · exact hr.ne'
    · exact hl.ne
  obtain ⟨H, hs, hc, hh, hp⟩ := compact_paths_through_finite hw u hu
  refine ⟨H, hs, hc, hh, fun i => ?_, fun i => ?_⟩
  · exact ⟨_, hp (i, false), (1, l), ⟨mem_univ _, hl⟩, rfl⟩
  · exact ⟨_, hp (i, true), (1, r), ⟨mem_univ _, hr⟩, rfl⟩

variable {Y : Type*} [TopologicalSpace Y] {f : Y → X}

/-- Lifting open annuli into a subspace does not require the subspace
itself to be open. -/
theorem lift_open_embedding {Z : Type*} [TopologicalSpace Z] {a : Z → X}
    (hf : IsEmbedding f) (ha : IsOpenEmbedding a) (hs : range a ⊆ range f) :
    ∃ b : Z → Y, IsOpenEmbedding b ∧ ∀ z, f (b z) = a z := by
  choose b hb using fun z => hs (mem_range_self (f := a) z)
  have heq : f ∘ b = a := funext hb
  refine ⟨b, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.isInducing.continuous_iff.mpr (heq.symm ▸ ha.continuous))
    (fun z w h => ha.injective (by rw [← hb, ← hb, h])) ?_, hb⟩
  intro U hU
  have he : b '' U = f ⁻¹' (a '' U) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hb z).symm⟩
    · rintro ⟨z, hz, hz'⟩
      exact ⟨z, hz, hf.injective ((hb z).trans hz')⟩
  rw [he]
  exact ((ha.isOpenMap) _ hU).preimage hf.continuous

/-- The nonseparating property is retained by every connected subspace
containing these annuli and the chosen paths. -/
theorem lift_annuli_of_paths [PreconnectedSpace Y] (hf : IsEmbedding f)
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hs : ∀ i, range (e i) ⊆ range f)
    {H : Set X} (hh : IsConnected H) (hH : H ⊆ range f)
    (hsub : H ⊆ (⋃ i, range fun z : Circle => e i (z, mid))ᶜ)
    (hl : ∀ i, (H ∩ e i '' (univ ×ˢ Iio mid)).Nonempty)
    (hr : ∀ i, (H ∩ e i '' (univ ×ˢ Ioi mid)).Nonempty) :
    ∃ b : ι → Circle × Band → Y, (∀ i, IsOpenEmbedding (b i)) ∧
      Pairwise (fun i j => Disjoint (range (b i)) (range (b j))) ∧
      IsConnected (⋃ i, range fun z : Circle => b i (z, mid))ᶜ := by
  choose b hb hfb using fun i => lift_open_embedding hf (he i) (hs i)
  have hdb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.mp (hd hij) (mem_range_self z)
      ⟨w, by rw [← hfb, hw, hfb]⟩
  have hconn : IsConnected (f ⁻¹' H) := by
    obtain ⟨x, hx⟩ := hh.nonempty
    obtain ⟨y, rfl⟩ := hH hx
    refine ⟨⟨y, hx⟩, hf.isInducing.isPreconnected_image.mp ?_⟩
    rw [image_preimage_eq_of_subset hH]
    exact hh.isPreconnected
  refine ⟨b, hb, hdb, connected_off_cores_of_paths hb hdb hconn ?_ ?_ ?_⟩
  · intro y hy hyn
    obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hyn
    exact hsub hy (mem_iUnion.mpr ⟨i, z, (hfb i _).symm⟩)
  · intro i
    obtain ⟨_, hy, z, hz, rfl⟩ := hl i
    exact ⟨_, show f (b i z) ∈ H from (hfb i z).symm ▸ hy, z, hz, rfl⟩
  · intro i
    obtain ⟨_, hy, z, hz, rfl⟩ := hr i
    exact ⟨_, show f (b i z) ∈ H from (hfb i z).symm ▸ hy, z, hz, rfl⟩

/-- Shrink the annulus to half width, leaving its core fixed. The closed
half-width band is a connected compact carrier for the new open annulus. -/
private theorem thin_band :
    ∃ (a : Band → Band) (L : Set Band), IsOpenEmbedding a ∧ a mid = mid ∧
      IsCompact L ∧ IsConnected L ∧ range a ⊆ L := by
  let a : Band → Band := fun t => ⟨(2 : ℝ)⁻¹ * t.val, by
    obtain ⟨hl, hr⟩ := t.property
    constructor <;> linarith⟩
  let l : Band := ⟨-1/2, by constructor <;> norm_num⟩
  let r : Band := ⟨1/2, by constructor <;> norm_num⟩
  have he : IsOpenEmbedding (Subtype.val : Band → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  have him : Subtype.val '' Icc l r = Icc (l : ℝ) (r : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, l.property.1.trans_le hx.1, hx.2.trans_lt r.property.2⟩, hx, rfl⟩
  refine ⟨a, Icc l r, he.of_comp a ?_, Subtype.ext (mul_zero _), ?_, ?_, ?_⟩
  · exact (Homeomorph.mulLeft₀ ((2 : ℝ)⁻¹) (by norm_num)).isOpenEmbedding.comp he
  · apply he.toIsEmbedding.isCompact_iff.mpr
    rw [him]
    exact isCompact_Icc
  · have hlr : (l : ℝ) ≤ r := by norm_num [l, r]
    refine ⟨⟨l, le_rfl, hlr⟩, he.toIsEmbedding.isInducing.isPreconnected_image.mp ?_⟩
    rw [him]
    exact isPreconnected_Icc
  · rintro _ ⟨t, rfl⟩
    change (-1 : ℝ) / 2 ≤ 2⁻¹ * t.val ∧ (2 : ℝ)⁻¹ * t.val ≤ 1 / 2
    obtain ⟨hl, hr⟩ := t.property
    constructor <;> linarith

private theorem attach_compact_collars [Finite ι] {H : Set X}
    (hc : IsCompact H) (hh : IsConnected H) {L : ι → Set X}
    (hlc : ∀ i, IsCompact (L i)) (hlh : ∀ i, IsConnected (L i))
    (hm : ∀ i, (H ∩ L i).Nonempty) :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ H ⊆ K ∧ ∀ i, L i ⊆ K := by
  let F : Option ι → Set X := fun j => j.elim H fun i => H ∪ L i
  have h1 : ∀ j, IsCompact (F j) := by
    rintro (_ | i)
    · exact hc
    · exact hc.union (hlc i)
  have h2 : ∀ j, IsPreconnected (F j) := by
    rintro (_ | i)
    · exact hh.isPreconnected
    · exact (hh.union (hm i) (hlh i)).isPreconnected
  obtain ⟨x, hx⟩ := hh.nonempty
  have h3 (j) : x ∈ F j := by
    cases j
    · exact hx
    · exact .inl hx
  refine ⟨⋃ j, F j, isCompact_iUnion h1, ⟨⟨x, mem_iUnion.mpr ⟨none, hx⟩⟩,
    isPreconnected_iUnion ⟨x, mem_iInter.mpr h3⟩ h2⟩,
    subset_iUnion F none, fun i => ?_⟩
  exact Subset.trans (subset_union_right (s := H)) (subset_iUnion F (some i))

variable {N : Type*} [TopologicalSpace N] {S : Set N} {k : ℕ}

/-- A finite nonseparating system on a possibly noncompact surface
is witnessed on every connected subsurface containing a suitable
compact connected set. In particular no condition at the ends enters. -/
theorem localize_handle_system [T2Space S] [LocallyPathConnectedSpace S]
    (hs : has_handle_system S k) :
    ∃ K : Set N, K ⊆ S ∧ IsCompact K ∧ IsConnected K ∧
      ∀ C, K ⊆ C → C ⊆ S → IsConnected C → has_handle_system C k := by
  obtain ⟨e, he, hd, hc⟩ := hs
  obtain ⟨a, L, ha, ha₀, hlc, hlh, hal⟩ := thin_band
  let b := fun i => e i ∘ Prod.map (id : Circle → Circle) a
  have hb (i) : IsOpenEmbedding (b i) :=
    (he i).comp (IsOpenEmbedding.id.prodMap ha)
  have hdb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)) :=
    fun i j h => (hd h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  have hp : IsPathConnected (⋃ i, range fun z : Circle => b i (z, mid))ᶜ := by
    have hc' : IsConnected (⋃ i, range fun z : Circle => b i (z, mid))ᶜ := by
      simpa only [b, Function.comp_apply, Prod.map_apply, id_eq, ha₀] using hc
    have hop : IsOpen (⋃ i, range fun z : Circle => b i (z, mid))ᶜ :=
      (isCompact_iUnion (fun i => isCompact_range
        ((hb i).continuous.comp (continuous_id.prodMk continuous_const)))).isClosed.isOpen_compl
    exact hop.isConnected_iff_isPathConnected.mp hc'
  obtain ⟨H, hsH, hH, hcH, hleft, hright⟩ := compact_paths_between_sides hb hdb hp
  let U := fun i => e i '' (univ ×ˢ L)
  have hu (i) : range (b i) ⊆ U i := by
    rintro _ ⟨⟨z, t⟩, rfl⟩
    exact ⟨(z, a t), ⟨mem_univ _, hal (mem_range_self t)⟩, rfl⟩
  have hm (i) : (H ∩ U i).Nonempty := by
    obtain ⟨_, hx, z, _, rfl⟩ := hleft i
    exact ⟨_, hx, hu i (mem_range_self z)⟩
  obtain ⟨K, hK, hcK, hhK, huK⟩ := attach_compact_collars hH hcH
    (fun i => (isCompact_univ.prod hlc).image (he i).continuous)
    (fun i => (isConnected_univ.prod hlh).image _ (he i).continuous.continuousOn) hm
  refine ⟨Subtype.val '' K, image_subset_iff.mpr (fun x _ => x.property),
    hK.image continuous_subtype_val, hcK.image _ continuous_subtype_val.continuousOn, ?_⟩
  intro C hKC hCS hC
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp hC
  have hk : K ⊆ range (inclusion hCS) := by
    rw [range_inclusion]
    exact image_subset_iff.mp hKC
  exact lift_annuli_of_paths (IsEmbedding.inclusion hCS) hb hdb
    (fun i => (hu i).trans ((huK i).trans hk)) hcH (hhK.trans hk) hsH hleft hright

/-- For a compact exhaustion by subsurfaces it suffices to realize cut
systems in the original connected pieces. They need not be compact and
we never need a separate bound on the number of their ends. -/
theorem sum_handles_le_of_exhaustion {κ : Type*} [Fintype κ] [T2Space N]
    {g₀ : ℕ} (hg : genus_sum_le S g₀)
    (U : κ → Set N) [∀ i, LocallyPathConnectedSpace (U i)]
    (hu : ∀ i, U i ⊆ S) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hex : ∀ i K, K ⊆ U i → IsCompact K → IsConnected K →
      ∃ C, compact_subsurface C (U i) ∧ K ⊆ C)
    (d : κ → ℕ) (hs : ∀ i, has_handle_system (U i) (d i)) :
    ∑ i, d i ≤ g₀ := by
  have hw (i) : ∃ C, compact_subsurface C (U i) ∧ has_handle_system C (d i) := by
    obtain ⟨K, hKU, hc, hh, h⟩ := localize_handle_system (hs i)
    obtain ⟨C, hC, hKC⟩ := hex i K hKU hc hh
    exact ⟨C, hC, h C hKC hC.1 hC.2.2.1⟩
  choose C hC hh using hw
  exact hg.sum_le C d (fun i => (hC i).mono (hu i))
    (fun i j h => (hd h).mono (hC i).1 (hC j).1) hh

end RemovableSingularityLean.FiniteGenus
