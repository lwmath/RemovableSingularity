/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinGeodesic
public import RemovableSingularityLean.LocalGeometry.MinCut
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# A compact intrinsic ball inside a graph neighborhood

§2. The ambient surface may continue beyond the patch. A relative
neighborhood at the center suffices to find a common positive radius
for existence and the two null sets.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open OneSidedCurvature
open scoped ENNReal NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
  {x y : E} {R T : ℝ}

/-- A relative chart neighborhood contains a closed intrinsic ball inside
a compact part of its parameter domain. -/
theorem IsMetricGraph.exists_graphBallInside (h : IsMetricGraph u U X S)
    (hx : x ∈ U) (hn : X '' U ∈ 𝓝[S] X x) :
    ∃ R > 0, ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ GraphBallInside X S x R K := by
  obtain ⟨a, ha, hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.1.mem_nhds hx)
  obtain ⟨b, hb, hS⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hn
  obtain ⟨R, hr, hR⟩ := exists_between (lt_min ha hb)
  refine ⟨R, hr, Metric.closedBall x a, isCompact_closedBall _ _, hU, ?_⟩
  intro p hp ht
  have hd : dist p (X x) ≤ R := by
    rw [dist_comm, ← ENNReal.ofReal_le_ofReal_iff hr.le, ← edist_dist]
    exact (edist_le_intrinsicEDist _ _ _).trans ht
  obtain ⟨y, hy, rfl⟩ := hS ⟨Metric.mem_ball.mpr (hd.trans_lt (lt_min_iff.mp hR).2), hp⟩
  exact ⟨y, Metric.mem_closedBall.mpr ((h.2.2.2.2.1 y hy x hx).trans
    (hd.trans (lt_min_iff.mp hR).1.le)), rfl⟩

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A positive radius at each interior graph point. All noncentral
surface endpoints in the ball have minimizing unit rays. Failure of
extension or of a single local branch costs zero surface area. -/
theorem IsMetricGraph.exists_local_minimizing_radius {u : Plane → ℝ} {U : Set Plane}
    {X : Plane → Space} {x : Plane} (h : IsMetricGraph u U X S)
    (hx : x ∈ U) (hn : X '' U ∈ 𝓝[S] X x) :
    ∃ R > 0, (∀ p ∈ S, p ≠ X x → intrinsicEDist S (X x) p < ENNReal.ofReal R →
      ∃ (y : Plane) (T : ℝ) (z : ℝ → Plane × Plane), y ∈ U ∧ X y = p ∧ 0 < T ∧ T < R ∧
        intrinsicEDist S (X x) p = ENNReal.ofReal T ∧ IsUnitGraphRay u U x y T z) ∧
      surfaceMeasure Space (X '' (graphCutLocus u U X S x R ∪ graphBranchFailure u U X S x R)) = 0 := by
  obtain ⟨a, ha, K, hk, hKU, hi⟩ := h.exists_graphBallInside hx hn
  have hd : Module.finrank ℝ Plane = 2 := by simp
  obtain ⟨R, hr, hr', hreg⟩ := exists_subsegment_radius h hd hk hKU ha
  rw [zero_add] at hr'
  have hb : GraphBallInside X S x R K :=
    fun p hp ht => hi p hp (ht.trans (ENNReal.ofReal_le_ofReal hr'))
  refine ⟨R, hr, ?_, surfaceMeasure_graph_cut_union h hx hk hKU hb (hreg x)⟩
  intro p hp hne ht
  obtain ⟨y, hy, rfl⟩ := hb _ hp ht.le
  have hyx : y ≠ x := fun e => hne (congrArg X e)
  obtain ⟨hpos, hlt, he⟩ := h.distance_pos_lt hx (hKU hy) hyx ht
  obtain ⟨z, hz⟩ := h.exists_minimizing_ray hd hx hk hKU hb (hreg x) (hKU hy) hyx ht
  exact ⟨y, _, z, hKU hy, rfl, hpos, hlt, he, hz.1, hz.2.1, hz.2.2.1,
    fun t h' => hKU (hz.2.2.2.1 t h'), hz.2.2.2.2⟩

end RemovableSingularityLean.LocalGeometry
