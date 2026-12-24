/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarCovariant
public import RemovableSingularityLean.LocalGeometry.GraphVariation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Covariant variation at the start of a graph geodesic

§2. The connection correction cancels when we write
both components in a parallel frame. We can then differentiate the pair
at the initial time of each short flow using only a C² height.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Express the surface curvature term in graph coordinates at unit speed. -/
private theorem graphCurvatureMatrix_apply_of_unit {u : E → ℝ} {z : E × E}
    {P : E →L[ℝ] E} (hi : ∀ a b, graphMetric (fderiv ℝ u z.1) (P a) (P b) = ⟪a, b⟫)
    (hv : graphMetric (fderiv ℝ u z.1) z.2 z.2 = 1) (x : E) :
    P (graphCurvatureMatrix u z P x) =
      graphGauss (fderiv ℝ u z.1) (fderiv ℝ (fderiv ℝ u) z.1) •
        (P x - graphMetric (fderiv ℝ u z.1) z.2 (P x) • z.2) := by
  let a := graphFrameInv (fderiv ℝ u z.1) P z.2
  have ha : P a = z.2 := graphFrameInv_right hi z.2
  have hn : ‖a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, ← hi, ha, hv]
  change P (surfaceJacobiOperator _ a x) = _
  rw [surfaceJacobiOperator, smul_apply, sub_apply, hn, one_smul,
    ContinuousLinearMap.id_apply, rankOne_apply, map_smul, map_sub, map_smul, ha]
  rw [show ⟪a, x⟫ = graphMetric (fderiv ℝ u z.1) z.2 (P x) from inner_graphFrameInv _ _ _ _]

variable {u : E → ℝ} {U : Set E} {T : ℝ} {z : ℝ → E × E}
  {P : ℝ → E →L[ℝ] E} {Z : ℝ → E × E →L[ℝ] E × E}
local notation "I" => Icc (-T) T

/-- In a parallel frame the two entries are just the transported Jacobi data. -/
theorem polarCovariantPair_graphVariation (u : E → ℝ) (z : ℝ → E × E)
    (P : ℝ → E →L[ℝ] E) (Z : ℝ → E × E →L[ℝ] E × E) (t : ℝ) (w : E × E) :
    polarCovariantPair u (z t) (graphVariation u z P Z t w) =
      (P t (Z t w).1, P t (Z t w).2) := by
  simp only [polarCovariantPair, graphVariation, ContinuousLinearMap.comp_apply,
    graphFromFrame, graphFrameOut_apply, sub_add_cancel]

/-- At the start of a unit-speed segment the variation in covariant
coordinates has derivative given by the intrinsic Jacobi system. -/
theorem hasDerivAt_graphVariation_zero (hT : 0 < T) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I) (hm : ∀ t ∈ I, (z t).1 ∈ U)
    (hP : IsGraphParallel u z P T) (hZ : IsGraphJacobi u z P Z T)
    (hv : graphMetric (fderiv ℝ u (z 0).1) (z 0).2 (z 0).2 = 1) (w : E × E) :
    HasDerivAt (fun s => polarCovariantPair u (z s) (graphVariation u z P Z s w))
      (polarSystem u (z 0) (polarCovariantPair u (z 0) w)) 0 := by
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have hi := hP.isometry ho hu hm (fun s hs =>
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)) h0
  have hw : polarCovariantPair u (z 0) w = (P 0 (Z 0 w).1, P 0 (Z 0 w).2) := by
    rw [← polarCovariantPair_graphVariation u z P Z 0 w, graphVariation,
      ContinuousLinearMap.comp_apply, hZ.1, graphFromFrame, graphToFrame, graphFrameOut_in hi]
  simp only [polarCovariantPair_graphVariation, hw, polarSystem_apply]
  have hx := hasDerivAt_graphFromFrame hP h0 (hZ.2.1 w 0 h0)
  have hy := (hP.2 0 h0).clm_apply (hZ.2.2 w 0 h0)
  refine hx.prodMk (hy.congr_deriv ?_)
  rw [ContinuousLinearMap.comp_apply, neg_apply, map_neg,
    graphCurvatureMatrix_apply_of_unit hi hv, ← sub_eq_add_neg]

end RemovableSingularityLean.LocalGeometry
