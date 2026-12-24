/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinCompact
import RemovableSingularityLean.LocalGeometry.MinCompactODE
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compactness of bounded graph rays

§2 of `p:flow`. A unit graph velocity has coordinate norm at most one.
Over a compact subset of the chart this confines position and velocity to a
compact set on which the spray is continuous. The result holds for every
unit speed geodesic in the region, including minimizing segments.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U K : Set E} {u : E → ℝ} {R : ℝ}

/-- The graph unit tangent bundle over a compact subset of the chart is compact. -/
theorem isCompact_graph_unit_tangent (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact {z : E × E | z.1 ∈ K ∧ graphMetric (fderiv ℝ u z.1) z.2 z.2 = 1} := by
  let B := K ×ˢ closedBall (0 : E) 1
  let F : E × E → ℝ := fun z => graphMetric (fderiv ℝ u z.1) z.2 z.2
  have hB : IsCompact B := hK.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn F B := by
    have hp := (hu.fderiv_of_isOpen ho (m := 1) (by decide)).continuousOn
    have hs : MapsTo (Prod.fst : E × E → E) B U := fun _ h => hKU h.1
    have h := (hp.comp continuousOn_fst hs).clm_apply continuousOn_snd
    exact (continuousOn_snd.inner continuousOn_snd).add (h.mul h)
  have he : {z : E × E | z.1 ∈ K ∧ F z = 1} = B ∩ F ⁻¹' {1} := by
    ext z
    constructor
    · rintro ⟨hk, hz⟩
      refine ⟨⟨hk, mem_closedBall_zero_iff.mpr ?_⟩, hz⟩
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      simp only [F, graphMetric, real_inner_self_eq_norm_sq] at hz
      exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans_eq hz
    · exact fun h => ⟨h.1.1, h.2⟩
  change IsCompact {z : E × E | z.1 ∈ K ∧ F z = 1}
  rw [he]
  exact hB.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hB.isClosed isClosed_singleton)
    inter_subset_left

/-- Compactness of the lengths, initial velocities and endpoints of graph
rays from a fixed center with bounded length and compact containment. -/
theorem isCompact_graphRayEnds (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hR : 0 < R) (x : E) :
    IsCompact (graphRayEnds u K x R) := by
  have hS := isCompact_graph_unit_tangent ho hu hK hKU
  have h := isCompact_integralCurve_ends hS
    ((continuousOn_graphSpray ho hu).mono (fun _ hz => ⟨hKU hz.1, mem_univ _⟩)) hR
  let P := ℝ × (E × E) × (E × E)
  have hx : IsClosed {p : P | p.2.1.1 = x} :=
    isClosed_eq continuous_snd.fst.fst continuous_const
  have hf : Continuous (fun p : P => (p.1, p.2.1.2, p.2.2.1)) :=
    continuous_fst.prodMk (continuous_snd.fst.snd.prodMk continuous_snd.snd.fst)
  refine Eq.mp (congrArg IsCompact ?_) ((h.inter_right hx).image hf)
  ext p
  constructor
  · rintro ⟨q, ⟨⟨ht, z, ha, hb, hz, hm⟩, hq⟩, rfl⟩
    exact ⟨ht, z, (congrArg Prod.fst ha).trans hq, congrArg Prod.snd ha, congrArg Prod.fst hb,
      hz, fun _ hs => (hm hs).1, fun _ hs => (hm hs).2⟩
  · rintro ⟨ht, z, hx', ha, hb, hz, hk, hs⟩
    refine ⟨(p.1, z 0, z p.1), ⟨⟨ht, z, rfl, rfl, hz, fun t h' =>
      ⟨hk t h', hs t h'⟩⟩, hx'⟩, ?_⟩
    exact Prod.ext rfl (Prod.ext ha hb)

end RemovableSingularityLean.LocalGeometry
