/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassDistances
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.PairwiseChain
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Positivity

/-!
# Counting intrinsic cutoff centers by a local integral

§4. Maximal separation at twice the scale covers the
candidate set. The smaller intrinsic balls are disjoint, so the cost
of each center can be summed against the weight on the outer region.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem tube_ball_measurable {S : Set E3} (hs : embedded_surface S) (z : E3) (t : ℝ) :
    MeasurableSet {y ∈ S | intrinsicEDist S z y < E t} := by
  have hd : Measurable (fun y : S => intrinsicEDist S z y) :=
    (continuousOn_iff_continuous_domRestrict.mp (mass_distance_continuous hs z)).measurable
  have he : {y ∈ S | intrinsicEDist S z y < E t} = ((↑) : S → E3) '' {y : S | intrinsicEDist S z y < E t} := by
    ext y
    exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨w,hw,rfl⟩; exact ⟨w.property,hw⟩⟩
  rw [he]
  exact (measurableSet_gap_surface hs).subtype_image (measurableSet_lt hd measurable_const)

theorem tube_ball_packing {S A V : Set E3} {t c : ℝ} {W : E3 → ℝ≥0∞}
    (hs : embedded_surface S) (ht : 0 < t) (ha : A ⊆ S)
    (hk : ∃ K : Set E3, IsCompact K ∧ K ⊆ S ∧ A ⊆ K)
    (hi : ∀ x ∈ A, ∀ y ∈ S, intrinsicEDist S x y < E t → y ∈ V)
    (hb : ∀ x ∈ A, E c ≤ ∫⁻ y in {y ∈ S | intrinsicEDist S x y < E t}, W y ∂μ) :
    ∃ Z : Set E3, Z.Finite ∧ Z ⊆ A ∧
      (∀ x ∈ A, ∃ z ∈ Z, intrinsicEDist S z x < E (2 * t)) ∧
      Nat.card Z * E c ≤ ∫⁻ y in S ∩ V, W y ∂μ := by
  obtain ⟨K,hk',hks,hak⟩ := hk
  have ht' : 0 < 2 * t := by positivity
  let F : Set (Set E3) := {Z | Z ⊆ A ∧
    Z.Pairwise fun x y => E (2 * t) ≤ intrinsicEDist S x y}
  obtain ⟨Z,hZ,hmax⟩ := zorn_subset F (by
    intro C hc hch
    refine ⟨⋃₀ C,⟨sUnion_subset (fun _ h => (hc h).1),?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    exact hch.pairwise_sUnion.mpr fun _ h => (hc h).2)
  have hz := mass_packing hs hk' hks (hZ.1.trans hak) ht' hZ.2
  refine ⟨Z,hz,hZ.1,?_,?_⟩
  · intro x hx
    by_contra! hno
    have hins : insert x Z ∈ F := by
      refine ⟨insert_subset hx hZ.1,hZ.2.insert ?_⟩
      intro y hy _
      exact ⟨by rw [intrinsicEDist_comm]; exact hno y hy,hno y hy⟩
    have hxZ := hmax hins (subset_insert x Z) (mem_insert x Z)
    have h := hno x hxZ
    rw [intrinsicEDist_self (ha hx)] at h
    exact (ENNReal.ofReal_pos.mpr ht').not_ge h
  let U := fun z => {y ∈ S | intrinsicEDist S z y < E t}
  have hm (z) (_ : z ∈ Z) : MeasurableSet (U z) := by
    exact tube_ball_measurable hs z t
  have hdis : Z.PairwiseDisjoint U := by
    intro x hx z hz' hne
    refine disjoint_left.mpr fun y hy hy' => ?_
    have h := (intrinsicEDist_triangle S x y z).trans_lt
      (ENNReal.add_lt_add hy.2 ((intrinsicEDist_comm S y z).trans_lt hy'.2))
    rw [← ENNReal.ofReal_add ht.le ht.le,← two_mul] at h
    exact h.not_ge (hZ.2 hx hz' hne)
  have hu : (⋃ z ∈ Z, U z) ⊆ S ∩ V :=
    iUnion₂_subset fun z hz' y hy => ⟨hy.1,hi z (hZ.1 hz') y hy.1 hy.2⟩
  have hsum : (∑' _ : Z, E c) = Nat.card Z * E c := by
    let := hz.fintype
    rw [tsum_fintype,Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine le_trans ?_ (lintegral_mono_set hu)
  rw [← hsum,lintegral_biUnion hz.countable hm hdis]
  exact tsum_le_tsum fun z : Z => hb z (hZ.1 z.property)

end RemovableSingularityLean.OneSidedCurvature
