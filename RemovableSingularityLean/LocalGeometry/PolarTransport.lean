/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarFrame
import RemovableSingularityLean.LocalGeometry.PolarSolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Transverse transport on a graph geodesic segment

§2. On any forward segment contained in a single C² graph
chart, solve the scalar Jacobi equation and transport the initial
transverse vector. The graph metric is preserved along both parallel
fields, so the velocity and the transported vector remain orthonormal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : ℝ} {U : Set E} {u : E → ℝ} {z : ℝ → E × E}
local notation "I" => Icc 0 T

/-- Two parallel vector fields on the segment have constant graph pairing. -/
theorem graphMetric_eq_initial_of_parallel (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : ∀ t ∈ I, HasDerivAt z (graphSpray u (z t)) t)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) {a b : ℝ → E}
    (ha : ∀ t ∈ I, HasDerivAt a (-(graphGamma u (z t)) (a t)) t)
    (hb : ∀ t ∈ I, HasDerivAt b (-(graphGamma u (z t)) (b t)) t) :
    ∀ t ∈ I, graphMetric (fderiv ℝ u (z t).1) (a t) (b t) =
      graphMetric (fderiv ℝ u (z 0).1) (a 0) (b 0) := by
  let g := fun t => graphMetric (fderiv ℝ u (z t).1) (a t) (b t)
  have hg (t : ℝ) (ht : t ∈ I) (s : Set ℝ) : HasDerivWithinAt g 0 s t := by
    have hp := ((hu.fderiv_of_isOpen ho (m := 1) (by decide)).contDiffAt
      (ho.mem_nhds (hm t ht))).differentiableAt one_ne_zero
    have hx : HasDerivAt (fun r => (z r).1) (z t).2 t :=
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t ht)
    exact hasDerivWithinAt_graphMetric_parallel
      (hp.hasFDerivAt.comp_hasDerivWithinAt t hx.hasDerivWithinAt)
      (ha t ht).hasDerivWithinAt (hb t ht).hasDerivWithinAt
  exact constant_of_has_deriv_right_zero (f := g)
    (fun t ht => (hg t ht I).continuousWithinAt)
    (fun t ht => hg t (Ico_subset_Icc_self ht) (Ici t))

/-- The polar scalar solution and the parallel unit transverse field exist
on the entire prescribed segment, including both endpoints. -/
theorem exists_polar_transport (hT : 0 < T) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : ∀ t ∈ I, HasDerivAt z (graphSpray u (z t)) t)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) {n : E}
    (hv : graphMetric (fderiv ℝ u (z 0).1) (z 0).2 (z 0).2 = 1)
    (hn : graphMetric (fderiv ℝ u (z 0).1) n n = 1)
    (hvn : graphMetric (fderiv ℝ u (z 0).1) (z 0).2 n = 0) :
    ∃ (j d : ℝ → ℝ) (N : ℝ → E), j 0 = 0 ∧ d 0 = 1 ∧ N 0 = n ∧
      (∀ t ∈ I, HasDerivAt j (d t) t) ∧
      (∀ t ∈ I, HasDerivAt d (-graphRayCurvature u z t * j t) t) ∧
      ∀ t ∈ I, HasDerivAt N (-(graphGamma u (z t)) (N t)) t ∧
        graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 = 1 ∧
        graphMetric (fderiv ℝ u (z t).1) (N t) (N t) = 1 ∧
        graphMetric (fderiv ℝ u (z t).1) (z t).2 (N t) = 0 := by
  have hc : ContinuousOn z I := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hmap : MapsTo z I (U ×ˢ univ) := fun t ht => ⟨hm t ht, mem_univ _⟩
  have hK : ContinuousOn (graphRayCurvature u z) I := by
    have hj := (continuousOn_graphJet ho (Subset.refl _) hu).comp hc hmap
    exact continuous_graphGauss.comp_continuousOn hj.fst
  obtain ⟨j, d, hj0, hd0, hj, hd⟩ := exists_scalar_polar_solution hT.le hK
  obtain ⟨N, hN0, hN⟩ := exists_linear_solution_on_segment hT.le
    ((continuousOn_graphGamma ho hu).comp hc hmap).neg n
  have hv' (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => (z s).2) (-(graphGamma u (z t)) (z t).2) t :=
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t ht)
  refine ⟨j, d, N, hj0, hd0, hN0, hj, hd, fun t ht => ⟨hN t ht, ?_, ?_, ?_⟩⟩
  · exact (graphMetric_eq_initial_of_parallel ho hu hz hm hv' hv' t ht).trans hv
  · rw [graphMetric_eq_initial_of_parallel ho hu hz hm hN hN t ht, hN0]
    exact hn
  · rw [graphMetric_eq_initial_of_parallel ho hu hz hm hv' hN t ht, hN0]
    exact hvn

end RemovableSingularityLean.LocalGeometry
