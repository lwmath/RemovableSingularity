/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinComparison
public import RemovableSingularityLean.LocalGeometry.MinCompactRays
public import RemovableSingularityLean.LocalGeometry.MinDistanceLocal

/-!
# Shortest geodesics on a compact interior graph ball

§2. The direct compactness argument first supplies a shortest
Lipschitz path. Before conjugacy, continuous induction along that path
selects a true geodesic with no greater length. The reverse inequality
uses the intrinsic length on the original surface.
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

local notation "d" => chartDistance S (X x) X

omit [FiniteDimensional ℝ E] in
theorem IsMetricGraph.distance_pos_lt (h : IsMetricGraph u U X S)
    (hx : x ∈ U) (hy : y ∈ U) (hne : y ≠ x)
    (ht : intrinsicEDist S (X x) (X y) < ENNReal.ofReal R) :
    0 < d y ∧ d y < R ∧ intrinsicEDist S (X x) (X y) = ENNReal.ofReal (d y) := by
  have hf := (ht.trans_le le_top).ne
  have hpos : 0 < intrinsicEDist S (X x) (X y) :=
    (edist_pos.mpr (fun he => hne (h.injOn hy hx he.symm))).trans_le
      (edist_le_intrinsicEDist _ _ _)
  have he := (ENNReal.ofReal_toReal hf).symm
  refine ⟨ENNReal.toReal_pos hpos.ne' hf, ?_, he⟩
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp (he.symm.trans_lt ht)

/-- Every noncentral point of the short ball is reached by a unit-speed
geodesic at precisely its intrinsic distance from the center. -/
theorem IsMetricGraph.exists_minimizing_ray (h : IsMetricGraph u U X S)
    (hd : Module.finrank ℝ E = 2) (hx : x ∈ U) (hk : IsCompact K) (hKU : K ⊆ U)
    (hi : GraphBallInside X S x R K) (hr : HasRegularGraphRays u U K x R)
    (hy : y ∈ U) (hne : y ≠ x)
    (ht : intrinsicEDist S (X x) (X y) < ENNReal.ofReal R) :
    ∃ z, IsUnitGraphRay u K x y (d y) z := by
  obtain ⟨hpos, hlt, he⟩ := h.distance_pos_lt hx hy hne ht
  obtain ⟨c, h0, h1, hm, hc, hc'⟩ := h.min_competitor hk hKU hi hx hy hpos.le hlt he
  have ha := isCompact_graphRayEnds h.1 h.2.1 hk hKU (hpos.trans hlt) x
  obtain ⟨_, L, hl, hmem⟩ :=
    h.rayBudget_of_competitor hd hx hKU hi ha hr hpos.le hlt h0 hm hc hc'
  change (L, c (d y)) ∈ graphRayLengths u K x R at hmem
  rw [h1, mem_graphRayLengths_iff] at hmem
  obtain ⟨hL, z, hz⟩ := hmem.resolve_left (fun h' => hne h'.2)
  have hb := h.intrinsic_le_time hz.2.2.1 (fun t h' => hKU (hz.2.2.2.1 t h'))
    hz.2.2.2.2 (right_mem_Icc.mpr hL.1)
  rw [hz.1, hz.2.1, he] at hb
  have heq : L = d y := le_antisymm hl ((ENNReal.ofReal_le_ofReal_iff hL.1).mp hb)
  exact ⟨z, heq ▸ hz⟩

/-- The compact set in the direct method is automatic for any minimizing
ray in the open chart, with the same bound as the original competitor. -/
theorem IsMetricGraph.ray_in_compact (h : IsMetricGraph u U X S)
    (hKU : K ⊆ U) (hi : GraphBallInside X S x R K) (ht : T ∈ Icc 0 R)
    {z : ℝ → E × E} (hz : IsUnitGraphRay u U x y T z) :
    IsUnitGraphRay u K x y T z := by
  refine ⟨hz.1, hz.2.1, hz.2.2.1, ?_, hz.2.2.2.2⟩
  intro t h'
  have hb := h.intrinsic_le_time hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 h'
  rw [hz.1] at hb
  have hm := hz.2.2.2.1 t h'
  obtain ⟨q, hq, he⟩ := hi _ (h.2.2.2.1 hm)
    (hb.trans (ENNReal.ofReal_le_ofReal (h'.2.trans ht.2)))
  exact h.injOn (hKU hq) hm he ▸ hq

end RemovableSingularityLean.LocalGeometry
