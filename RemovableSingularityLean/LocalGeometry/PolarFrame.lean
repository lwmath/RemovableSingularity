/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphFrameData
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Velocity and curvature in the parallel frame of a graph geodesic

§2. The velocity and the transported initial direction solve the
same linear equation along the fixed trajectory. Thus the frame velocity is
constant, and only the Gauss curvature varies in the surface Jacobi operator.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set
open scoped NNReal

/-- Uniqueness for a continuous linear system with initial time zero.
The integral curves need only have derivatives within the closed interval. -/
theorem eqOn_linear_solution_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {A : ℝ → X →L[ℝ] X} {f g : ℝ → X} (hT : 0 < T)
    (hA : ContinuousOn A (Icc (-T) T))
    (hf : IsIntegralCurveOn f (fun t => A t) (Icc (-T) T))
    (hg : IsIntegralCurveOn g (fun t => A t) (Icc (-T) T)) (h0 : f 0 = g 0) :
    EqOn f g (Icc (-T) T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC 0 ⟨neg_nonpos.mpr hT.le, hT.le⟩)⟩
  refine ODE_solution_unique_of_mem_Icc (v := fun t => A t) (s := fun _ => univ)
    (K := K) ?_ ⟨neg_lt_zero.mpr hT, hT⟩ hf.continuousOn ?_ (fun _ _ => mem_univ _)
    hg.continuousOn ?_ (fun _ _ => mem_univ _) h0
  · intro t ht
    have h : ‖A t‖₊ ≤ K := hC t (Ioo_subset_Icc_self ht)
    exact ((A t).lipschitzWith.weaken h).lipschitzOnWith
  · exact fun t ht => (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · exact fun t ht => (hg t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : ℝ} {U : Set E} {u : E → ℝ} {z : ℝ → E × E} {P : ℝ → E →L[ℝ] E}
local notation "I" => Icc (-T) T

/-- Determinant of the graph shape endomorphism along the base trajectory.
For a two-dimensional graph this is its Gauss curvature along the ray. -/
@[expose] noncomputable def graphRayCurvature (u : E → ℝ) (z : ℝ → E × E) (t : ℝ) : ℝ :=
  graphGauss (fderiv ℝ u (z t).1) (fderiv ℝ (fderiv ℝ u) (z t).1)

theorem continuousOn_graphRayCurvature (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : ContinuousOn z I) (hm : ∀ t ∈ I, (z t).1 ∈ U) :
    ContinuousOn (graphRayCurvature u z) I := by
  have hj := (continuousOn_graphJet (L := univ) ho (Subset.refl _) hu).comp hz
    (fun t ht => ⟨hm t ht, mem_univ _⟩)
  exact continuous_graphGauss.comp_continuousOn hj.fst

/-- A geodesic's velocity in graph coordinates is the transport of its initial velocity. -/
theorem IsGraphParallel.velocity_eq (hP : IsGraphParallel u z P T) (hT : 0 < T)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) {a : E} (hv : (z 0).2 = graphBasis (fderiv ℝ u (z 0).1) a) :
    ∀ t ∈ I, (z t).2 = P t a := by
  have hc : ContinuousOn (fun t => -graphGamma u (z t)) I :=
    ((continuousOn_graphGamma ho hu).comp hz.continuousOn (fun t ht => ⟨hm t ht, mem_univ _⟩)).neg
  have he : EqOn (fun t => (z t).2) (fun t => P t a) I := by
    refine eqOn_linear_solution_Icc hT hc ?_ ?_ (by rw [hP.1, hv])
    · exact fun t ht => (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
    · intro t ht
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
        ((hP.2 t ht).clm_apply (hasDerivAt_const t a)).hasDerivWithinAt (s := I)
  exact fun _ ht => he ht

/-- Write the curvature matrix in terms of the fixed initial direction, including
the case of a stationary geodesic. -/
theorem IsGraphParallel.curvatureMatrix_eq (hP : IsGraphParallel u z P T)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) {t : ℝ} (ht : t ∈ I) {a : E} (hv : (z t).2 = P t a) :
    graphCurvatureMatrix u (z t) (P t) = surfaceJacobiOperator (graphRayCurvature u z t) a := by
  have hi := hP.isometry ho hu hm (fun s hs =>
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)) ht
  change surfaceJacobiOperator (graphRayCurvature u z t)
    (graphFrameInv (fderiv ℝ u (z t).1) (P t) (z t).2) = _
  rw [hv, graphFrameInv_left hi]

end RemovableSingularityLean.LocalGeometry
