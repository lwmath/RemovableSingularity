/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabFibers
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Integrating the local fiber bound over a measurable slab

§4. Pass to a countable subcover of the relative projection
neighborhoods and remove earlier pieces from each one. The finite
estimate applies to every initial segment. Taking their supremum
allows the slab to have infinite area.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory Topology
open scoped ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure E3

theorem tube_slab_integrate {P : E3 → Plane} {S : Set E3} {D : Set Plane} {b W : ℝ≥0∞}
    (hp : Continuous P) (hD : MeasurableSet D) (hm : MapsTo P S D)
    (hcount : ∀ y ∈ D, ∀ B : Finset E3, (↑B : Set E3) ⊆ {x ∈ S | P x = y} →
      B.card * b ≤ W)
    (hs : MeasurableSet S) (hl : ∀ x ∈ S, ∃ V ∈ 𝓝[S] x,
      ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ 2 * dist (P y) (P z)) :
    μ S * b ≤ 4 * (W * surfaceMeasure Plane D) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  let : Nonempty S := hS.to_subtype
  choose V hv hV using fun x : S => hl x x.property
  choose U ho hu hsub using fun x : S => mem_nhdsWithin.mp (hv x)
  obtain ⟨a,ha⟩ := (IsLindelof.of_coe (s := S)).indexed_countable_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩)
  let T (i : ℕ) := U (a i) ∩ S
  have ht (i) : MeasurableSet (T i) := (ho _).measurableSet.inter hs
  have hk := MeasurableSet.disjointed ht
  have he : (⋃ i, disjointed T i) = S := by
    rw [iUnion_disjointed]
    change (⋃ i, U (a i) ∩ S) = S
    rw [← iUnion_inter,inter_eq_self_of_subset_right ha]
  rw [← he,measure_iUnion (disjoint_disjointed T) hk,ENNReal.tsum_eq_iSup_nat,
    ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  let K := fun i : Fin n => disjointed T i.val
  have hd : Pairwise (fun i j => Disjoint (K i) (K j)) :=
    fun _ _ h => disjoint_disjointed T (fun he' => h (Fin.ext he'))
  have hpiece (i) : MeasurableSet (K i) ∧ K i ⊆ S ∧
      ∀ y ∈ K i, ∀ z ∈ K i, dist y z ≤ 2 * dist (P y) (P z) := by
    have h := disjointed_subset T i.val
    exact ⟨hk _,h.trans inter_subset_right,fun y hy z hz =>
      hV (a i.val) y (hsub _ (h hy)) z (hsub _ (h hz))⟩
  have hb := tube_slab_fibers hp hD hm hcount hpiece hd
  rw [measure_iUnion hd (fun i => (hpiece i).1),tsum_fintype] at hb
  rw [← Fin.sum_univ_eq_sum_range]
  exact hb

end RemovableSingularityLean.OneSidedCurvature
