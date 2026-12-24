/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.Sard
public import RemovableSingularityLean.Foundations.Genus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Disjoint compact regular enlargements inside an open properness window

The smooth-boundary reading of §1 may be tested on components of
regular superlevels. These lemmas use the project's scalar Sard theorem and
regular half-space charts. The level is inactive on the original compact set.
The sole open-image
input is the annulus case of invariance of domain. Classification and
two-sidedness are separate mathematical correspondence arguments.
-/

public section

open Set Metric Topology Filter MeasureTheory
open scoped ENNReal

namespace RemovableSingularityLean.FiniteGenus

section Transfer

/-- A closed set lying in the interior of a subspace cannot disconnect the
whole connected space if its complement in the subspace is connected. -/
theorem connected_compl_of_connected_subspace_compl
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {K A : Set X}
    (hK : IsClosed K) (hi : K ⊆ interior A) (hc : IsConnected (A \ K)) :
    IsConnected Kᶜ := by
  obtain ⟨p, hp, hn⟩ := hc.nonempty
  refine ⟨⟨p, hn⟩, ?_⟩
  intro u v hu hv hcov h₁ h₂
  have aux (a b : Set X) (ha : IsOpen a) (hb : IsOpen b) (hab : Kᶜ ⊆ a ∪ b)
      (hpa : p ∈ a) (hbn : (Kᶜ ∩ b).Nonempty) : (Kᶜ ∩ (a ∩ b)).Nonempty := by
    have hu' : (univ : Set X) ⊆ (a ∪ interior A) ∪ (b \ K) := by
      intro x _
      by_cases hx : x ∈ K
      · exact .inl (.inr (hi hx))
      exact (hab hx).elim (fun ha => .inl (.inl ha)) (fun hb => .inr ⟨hb, hx⟩)
    obtain ⟨q, hq, hqb⟩ := hbn
    obtain ⟨x, _, hxa, hxb, hx⟩ := isConnected_univ.isPreconnected _ _
      (ha.union isOpen_interior) (hb.sdiff hK) hu' ⟨p, trivial, .inl hpa⟩ ⟨q, trivial, hqb, hq⟩
    rcases hxa with hx' | hx'
    · exact ⟨x, hx, hx', hxb⟩
    obtain ⟨y, hy, hy'⟩ := hc.isPreconnected a b ha hb (fun _ hz => hab hz.2)
      ⟨p, ⟨hp, hn⟩, hpa⟩ ⟨x, ⟨interior_subset hx', hx⟩, hxb⟩
    exact ⟨y, hy.2, hy'⟩
  rcases hcov hn with h | h
  · exact aux u v hu hv hcov h h₂
  · rw [inter_comm u v]
    exact aux v u hv hu (union_comm u v ▸ hcov) h h₁

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

variable {N : Type*} [TopologicalSpace N] [T2Space N] {C D S : Set N} {k : ℕ}

/-- An embedding carrying each open annulus to an open annulus carries the
whole nonseparating system to a connected target. No openness of the
embedding along the boundary of the subspace is required. -/
theorem has_handle_system_of_open_annuli (hk : has_handle_system C k)
    (hd : IsConnected D) {f : C → D} (hf : IsEmbedding f)
    (ho : ∀ a : Circle × Band → C, IsOpenEmbedding a → IsOpen (range (f ∘ a))) :
    has_handle_system D k := by
  obtain ⟨a, h, hdis, hc⟩ := hk
  let : ConnectedSpace D := isConnected_iff_connectedSpace.mp hd
  refine ⟨fun i => f ∘ a i, fun i => ⟨hf.comp (h i).isEmbedding, ho _ (h i)⟩, ?_, ?_⟩
  · intro i j hij
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hf.injective).mpr (hdis hij)
  let K := ⋃ i, range (fun z : Circle => a i (z, mid))
  have hK : IsCompact K :=
    isCompact_iUnion fun i => isCompact_range
      ((h i).continuous.comp (continuous_id.prodMk continuous_const))
  have he : f '' K = ⋃ i, range (fun z : Circle => f (a i (z, mid))) := by
    unfold K
    rw [image_iUnion]
    simp_rw [← range_comp]
    rfl
  change IsConnected (⋃ i, range (fun z : Circle => f (a i (z, mid))))ᶜ
  rw [← he]
  apply connected_compl_of_connected_subspace_compl
    (A := range f) (hK.image hf.continuous).isClosed
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hy
    exact interior_maximal (show range (f ∘ a i) ⊆ range f from
      by rintro _ ⟨q, rfl⟩; exact ⟨a i q, rfl⟩) (ho _ (h i)) ⟨(z, mid), rfl⟩
  · have him : f '' Kᶜ = range f \ f '' K := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨mem_range_self _, fun ⟨w, hw, heq⟩ => hz (hf.injective heq ▸ hw)⟩
      · rintro ⟨⟨z, rfl⟩, hz⟩
        exact ⟨z, fun hw => hz ⟨z, hw, rfl⟩, rfl⟩
    rw [← him]
    exact hc.image _ hf.continuous.continuousOn

/-- In a boundaryless surface the open-image implication is exactly the
annulus case of invariance of domain. Only the ambient surface needs it. -/
theorem has_handle_system_in_larger_subsurface
    (hopen : ∀ a : Circle × Band → S, IsEmbedding a → IsOpen (range a))
    (hk : has_handle_system C k) (hCD : C ⊆ D) (hDS : D ⊆ S) (hd : IsConnected D) :
    has_handle_system D k := by
  apply has_handle_system_of_open_annuli hk hd (IsEmbedding.inclusion hCD)
  intro a ha
  have hf := IsEmbedding.inclusion hDS
  have ho := hopen _ (hf.comp ((IsEmbedding.inclusion hCD).comp ha.isEmbedding))
  rw [range_comp] at ho
  have hr := ho.preimage hf.continuous
  rw [hf.injective.preimage_image] at hr
  exact hr

end Transfer

variable {S W C V : Set E3}

/-- A component of a compact regular superlevel on the given surface.
The ambient C² function, level, transversality and component are explicit. -/
@[expose] def regular_superlevel_piece (D S : Set E3) : Prop :=
  ∃ (u : E3 → ℝ) (t : ℝ), ContDiff ℝ 2 u ∧ IsCompact (S ∩ {y | t ≤ u y}) ∧
    (∀ y ∈ S, u y = t → ∀ f, defines_surface_at 2 f S y →
      ∃ v, fderiv ℝ f y v = 0 ∧ fderiv ℝ u y v ≠ 0) ∧
    ∃ x ∈ S, t < u x ∧ D = connectedComponentIn (S ∩ {y | t ≤ u y}) x

/-- The nonzero tangential derivative gives half-space charts with the
second constraint set to the inactive constant one. -/
theorem regular_superlevel_piece.compact_subsurface {D : Set E3}
    (hr : regular_superlevel_piece D S) (hs : embedded_surface S) :
    compact_subsurface D S := by
  obtain ⟨u, t, hu, hc, hreg, x, hx, hgt, rfl⟩ := hr
  let L := S ∩ {y | t ≤ u y}
  have ht : Nonempty (ChartedSpace (EuclideanHalfSpace 2) L) := by
    apply charted_regular_double_cut (S := S) (g := fun y => u y - t)
      (h := fun _ => 1) finrank_euclideanSpace_fin
    · ext y
      simp only [L, mem_inter_iff, mem_ofPred_eq, sub_nonneg, zero_le_one, and_true]
    rintro y ⟨hy, _⟩
    obtain ⟨f, hf⟩ := hs y hy
    obtain ⟨hfd, hL⟩ := strict_surface_equation hf
    have hu' := hu.contDiffAt (x := y)
    have hud := hu'.hasStrictFDerivAt
      (hu'.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
    refine ⟨f, _, _, _, hfd, hL, hf.2.2, hud.sub_const t, hasStrictFDerivAt_const _ _,
      ?_, fun h => (one_ne_zero h).elim, fun _ h => (one_ne_zero h).elim⟩
    intro he
    obtain ⟨v, hv, hu₁⟩ := hreg y hy (sub_eq_zero.mp he) f hf
    exact transverse_coordinates hL hv hu₁
  rw [connectedComponentIn_eq_image (show x ∈ L from ⟨hx, hgt.le⟩)]
  exact compact_subsurface_of_component inter_subset_left hc ht _

/-- Enlarge a compact connected set inside any prescribed ambient open set.
The superlevel is compact by properness in W, with a regular value strictly
below the minimum on C. -/
theorem exists_regular_superlevel_piece (hs : embedded_surface S)
    (hp : proper_in S W) (hw : IsOpen W) (hC : C ⊆ S) (hc : IsCompact C) (hn : IsConnected C)
    (hv : IsOpen V) (hcv : C ⊆ V) :
    ∃ D, regular_superlevel_piece D S ∧ C ⊆ D ∧ D ⊆ V := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : E3)
  let O := V ∩ W ∩ ball 0 R
  have ho : IsOpen O := (hv.inter hw).inter isOpen_ball
  obtain ⟨u, he, hu, hb⟩ := ho.exists_contDiff_support_eq (n := 2)
  have hcu : ContDiff ℝ 2 u := hu
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hn.nonempty hu.continuous.continuousOn
  have hh : a ∈ Function.support u := he.symm ▸
    (show a ∈ O from ⟨⟨hcv ha, hp.1 (hC ha)⟩, hR ha⟩)
  have hpos : 0 < u a := lt_of_le_of_ne (hb (mem_range_self _)).1 (Ne.symm hh)
  have hit : ∃ t, t ∈ Ioo 0 (u a) ∧ ∀ y ∈ S, u y = t →
      ∀ f, defines_surface_at 2 f S y →
        ∃ v, fderiv ℝ f y v = 0 ∧ fderiv ℝ u y v ≠ 0 := by
    by_contra ht
    have hz : volume (Ioo 0 (u a)) = 0 := by
      apply measure_mono_null _ (ae_iff.mp (ae_regular_on_surface hs u))
      exact fun t ht' h => ht ⟨t, ht', fun y hy he' => h y hy he' hcu.contDiffAt⟩
    rw [Real.volume_Ioo] at hz
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpos)).ne' hz
  obtain ⟨t, hlt, hreg⟩ := hit
  let K := {y | t ≤ u y}
  have hko : K ⊆ O := by
    intro y hy
    rw [← he]
    exact (hlt.1.trans_le hy).ne'
  have hk : IsCompact K :=
    (isCompact_closedBall (0 : E3) R).of_isClosed_subset (isClosed_le continuous_const hu.continuous)
      (fun _ hy => ball_subset_closedBall (hko hy).2)
  have hsk := hp.isCompact_inter hk (fun _ hy => (hko hy).1.2)
  have hck : C ⊆ S ∩ K := fun _ hy => ⟨hC hy, hlt.2.le.trans (hmin hy)⟩
  refine ⟨connectedComponentIn (S ∩ K) a,
    ⟨u, t, hcu, hsk, hreg, a, hC ha, hlt.2, rfl⟩,
    hn.isPreconnected.subset_connectedComponentIn ha hck, ?_⟩
  exact fun _ hy => (hko (connectedComponentIn_subset _ _ hy).2).1.1

/-- Choose all regular enlargements at once. There is no bound on the
number of components of the ambient surface. -/
theorem disjoint_regular_superlevel_pieces (hs : embedded_surface S)
    (hp : proper_in S W) (hw : IsOpen W) {n : ℕ} (F : Fin n → Set E3)
    (hF : ∀ i, compact_subsurface (F i) S) (hd : Pairwise fun i j => Disjoint (F i) (F j)) :
    ∃ D : Fin n → Set E3, (∀ i, regular_superlevel_piece (D i) S ∧ F i ⊆ D i) ∧
      Pairwise fun i j => Disjoint (D i) (D j) := by
  have hsep : Pairwise fun i j => Disjoint (𝓝ˢ (F i)) (𝓝ˢ (F j)) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (hF i).2.1.isClosed (hF j).2.1.isClosed (hd hij)
  obtain ⟨V, hv, hdis⟩ := Pairwise.exists_mem_filter_basis_of_disjoint
    (l := fun i => 𝓝ˢ (F i)) hsep (fun i => hasBasis_nhdsSet (F i))
  choose D hD hFD hDV using fun i => exists_regular_superlevel_piece hs hp hw
    (hF i).1 (hF i).2.1 (hF i).2.2.1 (hv i).1 (hv i).2
  exact ⟨D, fun i => ⟨hD i, hFD i⟩, fun i j hij => (hdis hij).mono (hDV i) (hDV j)⟩

/-- A fixed bound can be tested using only maxima on disjoint connected
components of compact regular superlevels. The sole open-image input is
the annulus case of invariance of domain on S. -/
theorem genus_sum_le_iff_regular_superlevel_maxima
    (hs : embedded_surface S) (hp : proper_in S W) (hw : IsOpen W)
    (hopen : ∀ a : Circle × Ioo (-1 : ℝ) 1 → S, IsEmbedding a → IsOpen (range a))
    {g₀ : ℕ} :
    genus_sum_le S g₀ ↔
      ∀ (n : ℕ) (D : Fin n → Set E3), (∀ i, regular_superlevel_piece (D i) S) →
        Pairwise (fun i j => Disjoint (D i) (D j)) →
        ∃ g : Fin n → ℕ, (∀ i, is_cut_genus (D i) (g i)) ∧ (∑ i, g i) ≤ g₀ := by
  constructor
  · intro h n D hD hd
    exact genus_sum_le_iff_maxima.mp h n D (fun i => (hD i).compact_subsurface hs) hd
  · intro h n F k hF hd hk
    obtain ⟨D, hD, hdis⟩ := disjoint_regular_superlevel_pieces hs hp hw F hF hd
    obtain ⟨g, hg, hsum⟩ := h n D (fun i => (hD i).1) hdis
    apply le_trans _ hsum
    refine Finset.sum_le_sum fun i _ => (hg i).2 _ ?_
    have hdi := (hD i).1.compact_subsurface hs
    exact has_handle_system_in_larger_subsurface hopen (hk i) (hD i).2 hdi.1 hdi.2.2.1

end RemovableSingularityLean.FiniteGenus
