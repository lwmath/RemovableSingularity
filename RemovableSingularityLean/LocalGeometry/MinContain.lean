/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinGraph
public import RemovableSingularityLean.LocalGeometry.MinDistanceCompact

/-!
# Compact containment and competitors in a graph chart

§2. The ambient length of a unit speed ray bounds every initial
subsegment. Conversely the short competitors for the surface distance
admit base coordinates in the compact set.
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

theorem IsMetricGraph.intrinsic_le_time (h : IsMetricGraph u U X S)
    {z : ℝ → E × E}
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, (z t).1 ∈ U)
    (hv : ∀ t ∈ Icc 0 T, graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 = 1)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    intrinsicEDist S (X (z 0).1) (X (z s).1) ≤ ENNReal.ofReal s := by
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  simpa only [NNReal.coe_one, one_mul] using
    intrinsicEDist_le_of_lipschitzOnWith hs.1
      (fun t ht => h.2.2.2.1 (hm t (hsub ht))) ((h.lipschitz_ray hz hm hv).mono hsub)

theorem IsMetricGraph.mem_rayEnds (h : IsMetricGraph u U X S)
    (hKU : K ⊆ U) (hi : GraphBallInside X S x R K) (hT : T ∈ Icc 0 R)
    {z : ℝ → E × E} (h0 : (z 0).1 = x)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, (z t).1 ∈ U)
    (hv : ∀ t ∈ Icc 0 T, graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 = 1) :
    (T, (z 0).2, (z T).1) ∈ graphRayEnds u K x R := by
  refine ⟨hT, z, h0, rfl, rfl, hz, ?_, hv⟩
  intro t ht
  have hd := h.intrinsic_le_time hz hm hv ht
  rw [h0] at hd
  obtain ⟨w, hw, he⟩ := hi _ (h.2.2.2.1 (hm t ht))
    (hd.trans (ENNReal.ofReal_le_ofReal (ht.2.trans hT.2)))
  exact h.injOn (hKU hw) (hm t ht) he ▸ hw

omit [FiniteDimensional ℝ E] in
theorem IsMetricGraph.min_competitor (h : IsMetricGraph u U X S)
    (hK : IsCompact K) (hKU : K ⊆ U) (hi : GraphBallInside X S x R K)
    (hx : x ∈ U) (hy : y ∈ U) (hL : 0 ≤ T) (hlt : T < R)
    (hd : intrinsicEDist S (X x) (X y) = ENNReal.ofReal T) :
    ∃ c : ℝ → E, c 0 = x ∧ c T = y ∧
      MapsTo c (Icc 0 T) K ∧ LipschitzOnWith 1 c (Icc 0 T) ∧
      LipschitzOnWith 1 (X ∘ c) (Icc 0 T) := by
  obtain ⟨γ, h0, he, hm, hl⟩ := exists_min_path_of_intrinsicEDist hd hL hlt
    (hK.image_of_continuousOn (h.2.2.1.continuousOn.mono hKU))
    (h.2.2.2.1.mono_left hKU).image_subset (fun p hp ht => hi p hp ht.le)
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : γ s ∈ X '' K := hm hs
  choose! c hc hc' using hf
  have hl' : LipschitzOnWith 1 (X ∘ c) (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa only [Function.comp_apply, hc' s hs, hc' t ht] using hl.dist_le_mul s hs t ht
  refine ⟨c, h.injOn (hKU (hc _ (left_mem_Icc.mpr hL))) hx
    ((hc' _ (left_mem_Icc.mpr hL)).trans h0),
    h.injOn (hKU (hc _ (right_mem_Icc.mpr hL))) hy
      ((hc' _ (right_mem_Icc.mpr hL)).trans he), fun _ ht => hc _ ht, ?_, hl'⟩
  exact LipschitzOnWith.of_dist_le_mul fun s hs t ht =>
    (h.2.2.2.2.1 _ (hKU (hc s hs)) _ (hKU (hc t ht))).trans (hl'.dist_le_mul s hs t ht)

end RemovableSingularityLean.LocalGeometry
