/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinCut
public import RemovableSingularityLean.LocalGeometry.GraphApproximation
import Mathlib.Topology.ContinuousOn

/-!
# Cut locus on relatively compact open balls

§2. Only the open intrinsic ball must satisfy the curvature
ceiling. Restrict its compact container to the corresponding closed
curvature sublevel set and apply the comparison on smaller balls.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature MeasureTheory
open scoped ENNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem exists_smaller_cut_ball {u : Plane → ℝ} {U : Set Plane}
    {X : Plane → Space} {S : Set Space} {x y : Plane} {R : ℝ} (h : IsMetricGraph u U X S)
    (hx : x ∈ U) (hy : y ∈ graphCutLocus u U X S x R ∪ graphBranchFailure u U X S x R) :
    ∃ r ∈ Ioo 0 R, y ∈ graphCutLocus u U X S x r ∪ graphBranchFailure u U X S x r := by
  rcases hy with ⟨hy, T, z, ht, hlt, hz, he, hn⟩ | ⟨hy, hne, hlt, hn⟩
  · obtain ⟨r, hr, hr'⟩ := exists_between hlt
    exact ⟨r, ⟨ht.trans hr, hr'⟩, Or.inl ⟨hy, T, z, ht, hr, hz, he, hn⟩⟩
  · obtain ⟨ht, ht', he⟩ := h.distance_pos_lt hx hy hne hlt
    obtain ⟨r, hr, hr'⟩ := exists_between ht'
    exact ⟨r, ⟨ht.trans hr, hr'⟩, Or.inr ⟨hy, hne,
      he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr hr), hn⟩⟩

/-- A uniform comparison radius from a curvature ceiling on the open ball.
The compact chart container may include points of higher curvature. -/
theorem exists_open_graph_cut_radius (C : ℝ) :
    ∃ δ > 0, ∀ {u : Plane → ℝ} {U K : Set Plane} {X : Plane → Space} {S : Set Space}
      {x : Plane} {R : ℝ}, IsMetricGraph u U X S → x ∈ U → IsCompact K → K ⊆ U →
      (∀ q ∈ S, intrinsicEDist S (X x) q < ENNReal.ofReal R → q ∈ X '' K) →
      0 < R → R ≤ δ →
      (∀ y ∈ U, intrinsicEDist S (X x) (X y) < ENNReal.ofReal R →
        graphGauss (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y) ≤ C) →
      surfaceMeasure Space (X '' (graphCutLocus u U X S x R ∪ graphBranchFailure u U X S x R)) = 0 := by
  obtain ⟨δ, hδ, hreg⟩ := exists_regular_graph_rays (E := Plane) C
  refine ⟨δ, hδ, ?_⟩
  intro u U K X S x R h hx hk hKU hi _ hR hC
  let G := fun y => graphGauss (fderiv ℝ u y) (fderiv ℝ (fderiv ℝ u) y)
  let L := K ∩ G ⁻¹' Iic C
  have hc : ContinuousOn G K := (continuousOn_graphGauss_fderiv h.1 h.2.1).mono hKU
  have hl : IsCompact L := hk.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hk.isClosed isClosed_Iic) inter_subset_left
  have hLU : L ⊆ U := inter_subset_left.trans hKU
  have hd : Module.finrank ℝ Plane = 2 := by simp
  have hs : graphCutLocus u U X S x R ∪ graphBranchFailure u U X S x R ⊆ U :=
    union_subset (fun _ hy => hy.1) (fun _ hy => hy.1)
  apply surfaceMeasure_image_null_of_graph h.1 h.2.2.1 hs
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_differentiableAt_chartDistance h.1 h.2.2.1 h.2.2.2.1 (X x)] with y hy
  intro he
  obtain ⟨r, hr, he'⟩ := exists_smaller_cut_ball h hx he
  have hb : GraphBallInside X S x r L := by
    intro q hq ht
    have hlt := ht.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.1.le).mpr hr.2)
    obtain ⟨p, hp, rfl⟩ := hi _ hq hlt
    exact ⟨p, ⟨hp, hC p (hKU hp) hlt⟩, rfl⟩
  exact h.not_differentiableAt_cut hd hx hl hLU hb
    (hreg hd h.1 h.2.1 hLU (hr.2.le.trans hR) (fun _ hp => hp.2)) he' (hy (hs he))

end RemovableSingularityLean.LocalGeometry
