/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphApproximation
public import RemovableSingularityLean.LocalGeometry.GraphTrajectories
public import RemovableSingularityLean.LocalGeometry.GraphVariation
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth approximations with a common time interval and parallel frames

§2. Start from any compact set of initial positions and velocities
over the chart. Enlarge it before choosing the approximations. The time
interval, coefficient bound and bound on the model Jacobi maps work for
every graph and every initial point in the given compact set.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

open Metric

private theorem graph_compact_neighborhood {K U : Set E} (hk : IsCompact K)
    (ho : IsOpen U) (hsub : K ⊆ U) :
    ∃ L, IsCompact L ∧ L ⊆ U ∧ K ⊆ interior L := by
  obtain ⟨δ, hδ, h⟩ := hk.exists_cthickening_subset_open ho hsub
  exact ⟨cthickening δ K, hk.cthickening, h,
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)⟩

/-- Smooth graphs with controlled trajectories, parallel frames and Jacobi maps
on one time interval. The metric, curvature and spray limits for these same
graphs follow from graph_geometry_convergence and tendstoUniformlyOn_graphSpray. -/
theorem exists_graph_smooth_frames {U : Set E} {u : E → ℝ} {S : Set (E × E)}
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hs : IsCompact S) (hm : MapsTo Prod.fst S U) :
    ∃ K L, IsCompact K ∧ K ⊆ U ∧ IsCompact L ∧ S ⊆ interior (K ×ˢ L) ∧
    ∃ (f : ℕ → E → ℝ) (C T : ℝ), (∀ i, ContDiff ℝ ∞ (f i)) ∧
      TendstoUniformlyOn f u atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ u) atTop K ∧
      TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i))) (fderiv ℝ (fderiv ℝ u)) atTop K ∧
      1 ≤ C ∧ GraphBounds C K L u ∧ (∀ i, GraphBounds C K L (f i)) ∧ 0 < T ∧
      ∀ i, ∀ x ∈ S, ∃ (z : ℝ → E × E) (P : ℝ → E →L[ℝ] E) (Z : ℝ → E × E →L[ℝ] E × E),
        z 0 = x ∧ IsIntegralCurveOn z (fun _ => graphSpray (f i)) (Icc (-T) T) ∧
        MapsTo z (Icc (-T) T) (K ×ˢ L) ∧ IsGraphParallel (f i) z P T ∧
        (∀ t ∈ Icc (-T) T, ∀ v w, graphMetric (fderiv ℝ (f i) (z t).1) (P t v) (P t w) = ⟪v, w⟫) ∧
        IsGraphJacobi (f i) z P Z T ∧ graphVariation (f i) z P Z 0 = ContinuousLinearMap.id ℝ _ ∧
        (∀ t ∈ Icc (-T) T, ‖graphVariation (f i) z P Z t‖ ≤ C * (C * Real.exp (C * T))) := by
  obtain ⟨K, hk, hsub, hx⟩ :=
    graph_compact_neighborhood (hs.image continuous_fst) ho hm.image_subset
  obtain ⟨L, hL, _, hv⟩ := graph_compact_neighborhood (hs.image continuous_snd) isOpen_univ
    (subset_univ _)
  have hS : S ⊆ interior (K ×ˢ L) := by
    rw [interior_prod_eq]
    exact fun _ h => ⟨hx (mem_image_of_mem _ h), hv (mem_image_of_mem _ h)⟩
  obtain ⟨f, hf, h0, h1, h2⟩ := exists_graph_smooth_approximation ho hk hsub hu
  obtain ⟨C, hC, hB, hBi⟩ := graph_uniform_bounds ho hk hsub hL hu hf h1 h2
  obtain ⟨T, hT, hz⟩ := exists_graph_trajectories hf hC hBi hs hS
  refine ⟨K, L, hk, hsub, hL, hS, f, C, T, hf, h0, h1, h2, hC, hB, hBi, hT, ?_⟩
  intro i x h
  obtain ⟨z, he, hc, hr⟩ := hz i x h
  have hd : ContDiffOn ℝ 2 (f i) U := ((hf i).of_le (by simp)).contDiffOn
  have hU (t : ℝ) (ht : t ∈ Icc (-T) T) := hsub (hr ht).1
  obtain ⟨P, Z, hp, hj, hi⟩ := exists_graph_variation ho hd hT.le hc hU
  have hiso (t : ℝ) (ht : t ∈ Icc (-T) T) :=
    hp.isometry ho hd hU (fun s hs' =>
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hc s hs')) ht
  exact ⟨z, P, Z, he, hc, hr, hp, hiso, hj, hi, fun _ ht =>
    (graph_variation_bounds hC (hBi i) hr
      (fun s hs' => norm_graphFrame_le_one (hiso s hs')) hj ht).2.2.2.2⟩

end RemovableSingularityLean.LocalGeometry
