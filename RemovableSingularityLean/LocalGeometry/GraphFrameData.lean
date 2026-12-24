/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GraphSprayLimit
public import RemovableSingularityLean.LocalGeometry.GraphParallel
public import RemovableSingularityLean.LocalGeometry.GraphCoordinates
public import RemovableSingularityLean.LocalGeometry.GraphJacobi
public import RemovableSingularityLean.LocalGeometry.GraphShape
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Graph inputs for the parallel Jacobi system

§2. Construct the moving frame and the model Jacobi solution
simultaneously for all initial variations. In dimension two the coefficient
uses the determinant of the shape endomorphism. The identification with
the derivative of a smooth flow is a separate geometric step.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

local notation "EndE" => E →L[ℝ] E
local notation "Jet" => (Dual × Hess) × E

/-- The surface coefficient in parallel coordinates. Here E is the parameter
plane in the surface application. -/
@[expose] noncomputable def graphCurvatureMatrix (u : E → ℝ) (z : E × E) (P : EndE) :
    EndE :=
  let p := fderiv ℝ u z.1
  let H := fderiv ℝ (fderiv ℝ u) z.1
  surfaceJacobiOperator (graphGauss p H) (graphFrameInv p P z.2)

/-- The map from coordinate variations to frame components at a given time. -/
@[expose] noncomputable def graphToFrame (u : E → ℝ) (z : E × E) (P : EndE) :
    E × E →L[ℝ] E × E :=
  graphFrameIn (fderiv ℝ u z.1) P (graphGamma u z)

/-- The map from frame components to coordinate variations at a given time. -/
@[expose] noncomputable def graphFromFrame (u : E → ℝ) (z : E × E) (P : EndE) :
    E × E →L[ℝ] E × E :=
  graphFrameOut P (graphGamma u z)

theorem continuous_graphCurvatureMatrix_jet :
    Continuous (fun j : Jet × EndE => surfaceJacobiOperator (graphGauss j.1.1.1 j.1.1.2)
      (graphFrameInv j.1.1.1 j.2 j.1.2)) :=
  continuous_surfaceJacobiOperator.comp
    ((continuous_graphGauss.comp continuous_fst.fst).prodMk
      ((continuous_graphFrameInv.comp (continuous_fst.fst.fst.prodMk continuous_snd)).clm_apply
        continuous_fst.snd))

variable {U : Set E} {u : E → ℝ} {T : ℝ} {z : ℝ → E × E}
local notation "I" => Icc (-T) T

/-- In a parallel frame the coordinate velocity variation is the derivative
of the coordinate position variation. -/
theorem hasDerivAt_graphFromFrame {P : ℝ → E →L[ℝ] E} {X : ℝ → E} {Y : E} {t : ℝ}
    (hP : IsGraphParallel u z P T) (ht : t ∈ I) (hX : HasDerivAt X Y t) :
    HasDerivAt (fun r => P r (X r)) (graphFromFrame u (z t) (P t) (X t, Y)).2 t := by
  refine ((hP.2 t ht).clm_apply hX).congr_deriv ?_
  rw [graphFromFrame, graphFrameOut_apply, ContinuousLinearMap.comp_apply, neg_apply,
    add_comm, sub_eq_add_neg]

/-- Every solution of the spray on this interval admits a parallel orthonormal
frame and a single linear solution with the required initial coordinate data. -/
theorem exists_graph_frame_data (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hT : 0 ≤ T) (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ U) :
    ∃ (P : ℝ → EndE) (X Y : ℝ → E × E →L[ℝ] E),
      IsGraphParallel u z P T ∧
      (∀ t ∈ I, ∀ a b, graphMetric (fderiv ℝ u (z t).1) (P t a) (P t b) = ⟪a, b⟫) ∧
      (∀ w, (X 0 w, Y 0 w) = graphToFrame u (z 0) (P 0) w) ∧
      (∀ w, graphFromFrame u (z 0) (P 0) (X 0 w, Y 0 w) = w) ∧
      (∀ w, ∀ t ∈ I, HasDerivAt (fun r => X r w) (Y t w) t) ∧
      (∀ w, ∀ t ∈ I, HasDerivAt (fun r => Y r w)
        (-(graphCurvatureMatrix u (z t) (P t)) (X t w)) t) := by
  obtain ⟨P, hP, hIso⟩ := exists_graph_parallel_geodesic ho hu hT hz hm
  have hc : ContinuousOn z I := fun t ht => (hz t ht).continuousWithinAt
  have hj := (continuousOn_graphJet (L := univ) ho (Subset.refl _) hu).comp hc
    (fun t ht => ⟨hm t ht, mem_univ _⟩)
  have hA : ContinuousOn (fun t => graphCurvatureMatrix u (z t) (P t)) I :=
    continuous_graphCurvatureMatrix_jet.comp_continuousOn (hj.prodMk hP.continuousOn)
  obtain ⟨X, Y, hi, hx, hy⟩ := exists_graph_jacobi_system hT hA
    (graphToFrame u (z 0) (P 0))
  refine ⟨P, X, Y, hP, hIso, hi, ?_, hx, hy⟩
  intro w
  rw [hi]
  exact graphFrameOut_in (hIso 0 ⟨neg_nonpos.mpr hT, hT⟩) _ w

end RemovableSingularityLean.LocalGeometry
