/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Restoring a connecting family of annuli

§3. Inside one connected surface, suppose the complement of the cuts
is dense and every component has a representative in a given finite set.
If this complement is disconnected, some annulus joins two distinct
components. Restoring it saves one representative. This gives a cut-system
proof of the cycle bound, with loops and multiple edges allowed.
-/

public section

open Set Filter
open scoped Topology

namespace RemovableSingularityLean.FiniteGenus

variable {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X] {W : Set X}
  {A : ι → Set X}

private theorem joining_annulus (hd : Dense W) (ho : ∀ i, IsOpen (A i))
    (hcov : ∀ z ∉ W, ∃ i, z ∈ A i) (hdis : ¬ IsPreconnected W) :
    ∃ i, ∃ a ∈ W ∩ A i, ∃ b ∈ W ∩ A i, b ∉ connectedComponentIn W a := by
  unfold IsPreconnected at hdis
  simp only [not_forall] at hdis
  obtain ⟨U, V, hu, hv, hw, hwu, hwv, hno⟩ := hdis
  have hfull : univ ⊆ closure (W ∩ U) ∪ closure (W ∩ V) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.mpr hw]
    exact fun x _ => hd x
  have hleft : (univ ∩ closure (W ∩ U)).Nonempty :=
    hwu.mono fun _ h => ⟨mem_univ _, subset_closure h⟩
  have hright : (univ ∩ closure (W ∩ V)).Nonempty :=
    hwv.mono fun _ h => ⟨mem_univ _, subset_closure h⟩
  obtain ⟨z, _, hzu, hzv⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    _ _ isClosed_closure isClosed_closure hfull hleft hright
  have hzw : z ∉ W := by
    intro hz
    rcases hw hz with h | h
    · obtain ⟨x, hx, hxw, hxv⟩ := mem_closure_iff.mp hzv U hu h
      exact hno ⟨x, hxw, hx, hxv⟩
    · obtain ⟨x, hx, hxw, hxu⟩ := mem_closure_iff.mp hzu V hv h
      exact hno ⟨x, hxw, hxu, hx⟩
  obtain ⟨i, hi⟩ := hcov z hzw
  obtain ⟨a, ha, haw, hau⟩ := mem_closure_iff.mp hzu (A i) (ho i) hi
  obtain ⟨b, hb, hbw, hbv⟩ := mem_closure_iff.mp hzv (A i) (ho i) hi
  refine ⟨i, a, ⟨haw, ha⟩, b, ⟨hbw, hb⟩, ?_⟩
  intro hba
  have hsub := connectedComponentIn_subset W a
  obtain ⟨x, hx, hxuv⟩ := isPreconnected_connectedComponentIn U V hu hv (hsub.trans hw)
    ⟨a, mem_connectedComponentIn haw, hau⟩ ⟨b, hba, hbv⟩
  exact hno ⟨x, hsub hx, hxuv⟩

omit [PreconnectedSpace X] in
private theorem merge_representatives {B R : Set X} {a b : X} (hc : IsPreconnected B)
    (ha : a ∈ W ∩ B) (hb : b ∈ W ∩ B) (hne : b ∉ connectedComponentIn W a)
    (hrep : ∀ x ∈ W, ∃ y ∈ R, y ∈ connectedComponentIn W x) :
    ∃ r ∈ R, ∀ x ∈ W ∪ B, ∃ y ∈ R \ {r}, y ∈ connectedComponentIn (W ∪ B) x := by
  obtain ⟨r, hr, hra⟩ := hrep a ha.1
  obtain ⟨s, hs, hsb⟩ := hrep b hb.1
  have hrs : s ≠ r := by
    intro he
    subst s
    apply hne
    rw [connectedComponentIn_eq hra, ← connectedComponentIn_eq hsb]
    exact mem_connectedComponentIn hb.1
  have hbs : s ∈ connectedComponentIn (W ∪ B) b :=
    connectedComponentIn_mono b subset_union_left hsb
  have hba := hc.subset_connectedComponentIn ha.2 (show B ⊆ W ∪ B from subset_union_right) hb.2
  have hsa : s ∈ connectedComponentIn (W ∪ B) a := by
    rw [connectedComponentIn_eq hba]
    exact hbs
  refine ⟨r, hr, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨y, hy, hyx⟩ := hrep x hx
    by_cases h : y = r
    · subst y
      refine ⟨s, ⟨hs, hrs⟩, ?_⟩
      rw [connectedComponentIn_eq (connectedComponentIn_mono x subset_union_left hyx),
        ← connectedComponentIn_eq (connectedComponentIn_mono a subset_union_left hra)]
      exact hsa
    exact ⟨y, ⟨hy, h⟩, connectedComponentIn_mono x subset_union_left hyx⟩
  · refine ⟨s, ⟨hs, hrs⟩, ?_⟩
    rw [connectedComponentIn_eq (hc.subset_connectedComponentIn hx subset_union_right hb.2)]
    exact hbs

/-- The number of annuli needed to reconnect a nonempty dense complement
is strictly less than the number of chosen representatives. The latter
may include redundant or unused points. -/
theorem exists_connecting_annuli [Nonempty X] {W : Set X} (ho : ∀ i, IsOpen (A i))
    (hc : ∀ i, IsPreconnected (A i)) (hd : Dense W)
    (hcov : ∀ z ∉ W, ∃ i, z ∈ A i) {R : Set X} (hr : R.Finite)
    (hrep : ∀ x ∈ W, ∃ y ∈ R, y ∈ connectedComponentIn W x) :
    ∃ J : Set ι, J.Finite ∧ J.ncard < R.ncard ∧ IsConnected (W ∪ ⋃ i ∈ J, A i) := by
  by_cases hw : IsPreconnected W
  · obtain ⟨x, hx⟩ := hd.nonempty
    obtain ⟨y, hy, _⟩ := hrep x hx
    refine ⟨∅, finite_empty, ?_, ?_⟩
    · rw [ncard_empty]
      exact ncard_pos hr |>.mpr ⟨y, hy⟩
    · simpa using (show IsConnected W from ⟨⟨x, hx⟩, hw⟩)
  obtain ⟨i, a, ha, b, hb, hne⟩ := joining_annulus hd ho hcov hw
  obtain ⟨r, hr', hrep'⟩ := merge_representatives (hc i) ha hb hne hrep
  have hn := ncard_sdiff_singleton_add_one hr' hr
  obtain ⟨J, hJ, hlt, hconn⟩ := exists_connecting_annuli (W := W ∪ A i) (R := R \ {r}) ho hc
    (hd.mono (show W ⊆ W ∪ A i from subset_union_left))
    (fun z hz => hcov z (fun h => hz (.inl h))) (hr.subset sdiff_subset) hrep'
  refine ⟨insert i J, hJ.insert _, ?_, ?_⟩
  · have := ncard_insert_le i J
    omega
  · rwa [biUnion_insert, ← union_assoc]
termination_by R.ncard
decreasing_by omega

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

variable {e : ι → Circle × Band → X}

omit [PreconnectedSpace X] in
/-- A point on a core circle is approached by points of its own annulus
off that circle. Disjointness keeps these points off all the other circles. -/
theorem dense_off_cores (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    Dense (⋃ i, range fun z : Circle => e i (z, mid))ᶜ := by
  intro x
  by_cases hx : x ∈ ⋃ i, range fun z : Circle => e i (z, mid)
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hx
    have hc : Continuous (fun t : Band => e i (z, t)) :=
      (he i).continuous.comp (continuous_const.prodMk continuous_id)
    apply mem_closure_of_tendsto
      ((hc.tendsto mid).mono_left (nhdsWithin_le_nhds (s := Ioi mid)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro hm
    obtain ⟨j, w, hw⟩ := mem_iUnion.mp hm
    by_cases hij : i = j
    · subst j
      exact (ne_of_lt (show mid < t from ht)) (congrArg Prod.snd ((he i).injective hw))
    · exact disjoint_left.mp (hd hij) (show e i (z, t) ∈ range (e i) from ⟨_, rfl⟩) ⟨(w, mid), hw⟩
  · exact subset_closure hx

/-- For disjoint annuli on a connected surface, all but fewer than
R.ncard cores can be retained as a simultaneous nonseparating system.
The representative condition is supplied by the cut regions. -/
theorem nonseparating_core_family [Nonempty X] (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    {R : Set X} (hr : R.Finite)
    (hrep : let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
            ∀ x ∈ W, ∃ y ∈ R, y ∈ connectedComponentIn W x) :
    ∃ J : Set ι, J.Finite ∧ J.ncard < R.ncard ∧
      IsConnected (⋃ i ∈ Jᶜ, range fun z : Circle => e i (z, mid))ᶜ := by
  let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
  have hcov : ∀ z ∉ W, ∃ i, z ∈ range (e i) := by
    intro z hz
    obtain ⟨i, w, rfl⟩ := mem_iUnion.mp (notMem_compl_iff.mp hz)
    exact ⟨i, (w, mid), rfl⟩
  have : PreconnectedSpace Band := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨J, hj, hjr, hc⟩ := exists_connecting_annuli (A := fun i => range (e i))
    (fun i => (he i).isOpen_range) (fun i => isPreconnected_range (he i).continuous)
    (dense_off_cores he hd) hcov hr hrep
  refine ⟨J, hj, hjr, ?_⟩
  have heq : (⋃ i ∈ Jᶜ, range fun z : Circle => e i (z, mid))ᶜ =
      W ∪ ⋃ i ∈ J, range (e i) := by
    ext x
    constructor
    · intro h
      by_cases hx : x ∈ W
      · exact .inl hx
      obtain ⟨i, w, rfl⟩ := mem_iUnion.mp (notMem_compl_iff.mp hx)
      have hi : i ∈ J := Classical.byContradiction fun hn =>
        h (mem_iUnion₂.mpr ⟨i, hn, w, rfl⟩)
      exact .inr (mem_iUnion₂.mpr ⟨i, hi, (w, mid), rfl⟩)
    · intro hx h
      obtain ⟨i, hi, w, rfl⟩ := mem_iUnion₂.mp h
      rcases hx with hx | hx
      · exact hx (mem_iUnion.mpr ⟨i, w, rfl⟩)
      obtain ⟨j, hj', hxj⟩ := mem_iUnion₂.mp hx
      exact disjoint_left.mp (hd (show i ≠ j from fun hij => hi (hij.symm ▸ hj')))
        ⟨(w, mid), rfl⟩ hxj
  exact heq.symm ▸ hc

omit [PreconnectedSpace X] in
private theorem side_subset_component (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (i : ι) {U : Set Band} (hu : IsPreconnected U) (hz : mid ∉ U)
    {H : Set X} (hh : IsPreconnected H)
    (hsub : H ⊆ (⋃ i, range fun z : Circle => e i (z, mid))ᶜ)
    (hhit : (H ∩ e i '' (univ ×ˢ U)).Nonempty) {x : X} (hx : x ∈ H) :
    e i '' (univ ×ˢ U) ⊆ connectedComponentIn (⋃ i, range fun z : Circle => e i (z, mid))ᶜ x := by
  have hc := (isPreconnected_univ.prod hu).image (e i) (he i).continuous.continuousOn
  have hpart : e i '' (univ ×ˢ U) ⊆ (⋃ i, range fun z : Circle => e i (z, mid))ᶜ := by
    rintro _ ⟨⟨z, t⟩, ht, rfl⟩ h
    obtain ⟨j, w, hw⟩ := mem_iUnion.mp h
    by_cases hij : i = j
    · subst j
      have heq : mid = t := congrArg Prod.snd ((he i).injective hw)
      exact hz (heq.symm ▸ (show t ∈ U from ht.2))
    exact disjoint_left.mp (hd hij) (show e i (z, t) ∈ range (e i) from ⟨_, rfl⟩)
      ⟨(w, mid), hw⟩
  exact subset_union_right.trans ((hh.union' hhit hc).subset_connectedComponentIn
    (Or.inl hx) (union_subset hsub hpart))

private theorem preconnected_lower_side : IsPreconnected (Iio mid) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : (Subtype.val : Band → ℝ) '' Iio mid = Ioo (-1) 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.property.1, ht⟩
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.trans zero_lt_one⟩, hx.2, rfl⟩
  rw [he]
  exact isPreconnected_Ioo

private theorem preconnected_upper_side : IsPreconnected (Ioi mid) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : (Subtype.val : Band → ℝ) '' Ioi mid = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, t.property.2⟩
    · intro hx
      exact ⟨⟨x, neg_one_lt_zero.trans hx.1, hx.2⟩, hx.1, rfl⟩
  rw [he]
  exact isPreconnected_Ioo

/-- A connected set of paths in the cut complement meeting each side of
every annulus suffices to keep the complement connected inside a connected
core. There is no condition on how many ends remain outside that core. -/
theorem connected_off_cores_of_paths (he : ∀ i, Topology.IsOpenEmbedding (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    {H : Set X} (hh : IsConnected H)
    (hsub : H ⊆ (⋃ i, range fun z : Circle => e i (z, mid))ᶜ)
    (hleft : ∀ i, (H ∩ e i '' (univ ×ˢ Iio mid)).Nonempty)
    (hright : ∀ i, (H ∩ e i '' (univ ×ˢ Ioi mid)).Nonempty) :
    IsConnected (⋃ i, range fun z : Circle => e i (z, mid))ᶜ := by
  let W := (⋃ i, range fun z : Circle => e i (z, mid))ᶜ
  obtain ⟨x, hx⟩ := hh.nonempty
  have hreach (i) : W ∩ range (e i) ⊆ connectedComponentIn W x := by
    rintro _ ⟨hw, ⟨z, t⟩, rfl⟩
    have ht : t ≠ mid := by
      intro h
      subst t
      exact hw (mem_iUnion.mpr ⟨i, z, rfl⟩)
    rcases lt_or_gt_of_ne ht with hl | hr
    · exact side_subset_component he hd i preconnected_lower_side (lt_irrefl mid)
        hh.isPreconnected hsub (hleft i) hx ⟨(z, t), ⟨mem_univ _, hl⟩, rfl⟩
    · exact side_subset_component he hd i preconnected_upper_side (lt_irrefl mid)
        hh.isPreconnected hsub (hright i) hx ⟨(z, t), ⟨mem_univ _, hr⟩, rfl⟩
  refine ⟨⟨x, hsub hx⟩, ?_⟩
  by_contra hn
  have hcov : ∀ z ∉ W, ∃ i, z ∈ range (e i) := by
    intro z hz
    obtain ⟨i, w, rfl⟩ := mem_iUnion.mp (notMem_compl_iff.mp hz)
    exact ⟨i, (w, mid), rfl⟩
  obtain ⟨i, a, ha, b, hb, hne⟩ := joining_annulus (A := fun i => range (e i))
    (dense_off_cores he hd) (fun i => (he i).isOpen_range) hcov hn
  apply hne
  rw [← connectedComponentIn_eq (hreach i ha)]
  exact hreach i hb

end RemovableSingularityLean.FiniteGenus
