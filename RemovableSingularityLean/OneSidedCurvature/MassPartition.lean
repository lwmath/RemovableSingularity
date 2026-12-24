/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCell
public import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Measurable partition for the mass estimate

§4. Split the union of the intrinsic balls into measurable
nearest-center cells. Each cell contains a full small intrinsic disk
on the curvature scale, even when the surface is disconnected.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry Filter Topology
open scoped ENNReal

variable {S C U V K : Set E3} {t d : ℝ}

local notation "δ" => intrinsicEDist S
local notation "κ" => gapBaseCurvature S

theorem measurableSet_massCell (hs : embedded_surface S) (hm : MeasurableSet S)
    (hc : C.Finite) (rank : E3 → ℕ) (t : ℝ) (z : E3) :
    MeasurableSet (massCell S C rank t z) := by
  let A (w : E3) : Set S := {x | δ z x < δ w x ∨ (δ z x ≤ δ w x ∧ rank z ≤ rank w)}
  have h (w : E3) : Measurable (fun x : S => δ w x) :=
    (continuousOn_iff_continuous_domRestrict.mp (mass_distance_continuous hs w)).measurable
  have ha (w : E3) : MeasurableSet (A w) := by
    have hc : MeasurableSet {y : S | rank z ≤ rank w} := by
      by_cases hw : rank z ≤ rank w <;> simp [hw]
    exact (measurableSet_lt (h z) (h w)).union ((measurableSet_le (h z) (h w)).inter hc)
  let D := {x : S | δ z x < ENNReal.ofReal (2 * t)}
  have hd : MeasurableSet D := measurableSet_lt (h z) measurable_const
  have he : massCell S C rank t z =
      ((↑) : S → E3) '' (D ∩ ⋂ w ∈ C, A w) := by
    ext x
    constructor
    · rintro ⟨hx,h₁,h₂⟩
      exact ⟨⟨x,hx⟩,⟨h₁,mem_iInter₂.mpr h₂⟩,rfl⟩
    · rintro ⟨y,⟨hy,h⟩,rfl⟩
      exact ⟨y.property,hy,mem_iInter₂.mp h⟩
  rw [he]
  exact hm.subtype_image (hd.inter (MeasurableSet.biInter hc.countable fun w _ => ha w))

theorem mass_partition (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hk : IsCompact K) (hku : K ⊆ U) (hw : ∀ x ∈ V, closedBall x (3 * t) ⊆ K)
    (ht : 0 < t) (hd : t ≤ d) (ht' : t ≤ 1 / 5) :
    ∃ (C : Set E3) (rank : E3 → ℕ), C.Finite ∧ C ⊆ S ∩ K ∧
      (C.Pairwise fun x y => ENNReal.ofReal t ≤ δ x y) ∧
      C.PairwiseDisjoint (massCell S C rank t) ∧
      {x ∈ S ∩ V | cappedRadius S d x < t} ⊆ ⋃ z ∈ C, massCell S C rank t z ∧
      ∀ z ∈ C, let D := massCell S C rank t z
        MeasurableSet D ∧ D ⊆ S ∩ K ∧ 1 / (2 * t) < κ z ∧
        ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) →
          y ∈ D ∧ κ y ≤ 2 * κ z := by
  obtain ⟨C,hc,hck,hsep,hcov,hcore⟩ := mass_center_cover hs hp hk hku hw ht hd ht'
  obtain ⟨rank,hr⟩ := Set.countable_iff_exists_injOn.mp hc.countable
  have hm : MeasurableSet S := by
    have he : S = closure S ∩ U := Subset.antisymm (subset_inter subset_closure hp.1) hp.2
    rw [he]
    exact isClosed_closure.measurableSet.inter ho.measurableSet
  refine ⟨C,rank,hc,hck,hsep,massCell_disjoint hr,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := hcov x hx.1 hx.2
    obtain ⟨w,hw,hcell⟩ := massCell_cover hc hx.1.1 hz hxz rank
    exact mem_iUnion₂.mpr ⟨w,hw,hcell⟩
  intro z hz D
  obtain ⟨hq,hk',hb⟩ := hcore z hz
  refine ⟨measurableSet_massCell hs hm hc rank t z,
    fun y hy => ⟨hy.1,hk' y hy.1 hy.2.1⟩,hq,?_⟩
  intro y hy hyd
  obtain ⟨hupper,hnear⟩ := hb y hy hyd
  refine ⟨⟨hy,?_,?_⟩,hupper⟩
  · have hq₀ : 0 < κ z := lt_trans (by positivity) hq
    refine hyd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * t)).mpr ?_)
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2 * t)).mp hq]
  intro w hw'
  by_cases he : w = z
  · exact Or.inr (by rw [he]; exact ⟨le_rfl, le_rfl⟩)
  · exact Or.inl (hnear w hw' he)

/-- The margin concerns only the part of the working region meeting the
surface. In particular a face disjoint from its closure costs no extra
distance. Choose the compact window once for all small positive scales. -/
theorem mass_partition_eventually (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (hk : IsCompact (closure (S ∩ V))) (hu : closure (S ∩ V) ⊆ U)
    (hd : 0 < d) :
    ∃ K : Set E3, IsCompact K ∧ K ⊆ U ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ (C : Set E3) (rank : E3 → ℕ), C.Finite ∧ C ⊆ S ∩ K ∧
        (C.Pairwise fun x y => ENNReal.ofReal t ≤ δ x y) ∧
        C.PairwiseDisjoint (massCell S C rank t) ∧
        {x ∈ S ∩ V | cappedRadius S d x < t} ⊆ ⋃ z ∈ C, massCell S C rank t z ∧
        (⋃ z ∈ C, massCell S C rank t z) =
          {x ∈ S | ∃ z ∈ C, δ x z < ENNReal.ofReal (2 * t)} ∧
        ∀ z ∈ C, let D := massCell S C rank t z
          MeasurableSet D ∧ D ⊆ S ∩ K ∧ 1 / (2 * t) < κ z ∧
          ∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) →
            y ∈ D ∧ κ y ≤ 2 * κ z := by
  obtain ⟨r,hr,hru⟩ := hk.exists_cthickening_subset_open ho hu
  refine ⟨_,hk.cthickening,hru,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < r / 3))] with t ht ht' h₁ h₂
  have hw (x) (hx : x ∈ S ∩ V) : closedBall x (3 * t) ⊆ cthickening r (closure (S ∩ V)) :=
    (closedBall_subset_closedBall (by linarith [show t < r / 3 from h₂] : 3 * t ≤ r)).trans
      (closedBall_subset_cthickening (subset_closure hx) r)
  obtain ⟨C,rank,hc,hck,hs',hdis,hcov,hcell⟩ :=
    mass_partition hs hp ho hk.cthickening hru hw ht
      (show t < d from ht').le (show t < 1 / 5 from h₁).le
  refine ⟨C,rank,hc,hck,hs',hdis,fun x hx => hcov ⟨⟨hx.1.1,hx.1⟩,hx.2⟩,?_,hcell⟩
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp hx
    exact ⟨h.1,z,hz,(intrinsicEDist_comm S x z).trans_lt h.2.1⟩
  · rintro ⟨hx,z,hz,h⟩
    obtain ⟨w,hw,hcell⟩ := massCell_cover hc hx hz h rank
    exact mem_iUnion₂.mpr ⟨w,hw,hcell⟩

end RemovableSingularityLean.OneSidedCurvature
