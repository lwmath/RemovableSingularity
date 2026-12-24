/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowCurvature
public import RemovableSingularityLean.LocalGeometry.GraphTransport
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Jacobi systems in a parallel frame

§2. Given the curvature coefficient in the frame and an initial map from
variations to Jacobi data, solve the two equations simultaneously for all variations.
The coefficient need only be continuous on the time interval. The identification with
the differential of a smooth geodesic flow is a separate geometric step.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : ℝ}

section Linear

variable [NormedSpace ℝ E]

/-- First-order system associated to the second-order equation X″ = −A X. -/
@[expose] noncomputable def graphJacobiBlock (A : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.snd ℝ E E).prod (-(A.comp (ContinuousLinearMap.fst ℝ E E)))

theorem graphJacobiBlock_apply (A : E →L[ℝ] E) (z : E × E) :
    graphJacobiBlock A z = (z.2, -A z.1) := rfl

theorem continuous_graphJacobiBlock : Continuous (graphJacobiBlock (E := E)) := by
  unfold graphJacobiBlock
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    (continuous_const.prodMk (continuous_id.clm_comp continuous_const).neg)

/-- A single operator solution gives a Jacobi pair for every initial direction. -/
theorem exists_graph_jacobi_system [CompleteSpace E] {A : ℝ → E →L[ℝ] E}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc (-T) T)) (q : F →L[ℝ] E × E) :
    ∃ X Y : ℝ → F →L[ℝ] E, (∀ w, (X 0 w, Y 0 w) = q w) ∧
      (∀ w, ∀ t ∈ Icc (-T) T, HasDerivAt (fun r => X r w) (Y t w) t) ∧
      (∀ w, ∀ t ∈ Icc (-T) T, HasDerivAt (fun r => Y r w) (-(A t) (X t w)) t) := by
  obtain ⟨Z, hZ0, hZ⟩ :=
    exists_graph_transport hT (continuous_graphJacobiBlock.comp_continuousOn hA) q
  let L := ContinuousLinearMap.fst ℝ E E
  let R := ContinuousLinearMap.snd ℝ E E
  have hz (w : F) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      HasDerivAt (fun r => Z r w) (graphJacobiBlock (A t) (Z t w)) t := by
    simpa only [map_zero, zero_add, add_zero, ContinuousLinearMap.comp_apply,
      Function.comp_apply] using (hZ t ht).clm_apply (hasDerivAt_const t w)
  refine ⟨fun t => L.comp (Z t), fun t => R.comp (Z t), ?_, ?_, ?_⟩
  · exact fun w => DFunLike.congr_fun hZ0 w
  · exact fun w t ht => L.hasFDerivAt.comp_hasDerivAt t (hz w t ht)
  · exact fun w t ht => R.hasFDerivAt.comp_hasDerivAt t (hz w t ht)

end Linear

/-- Jacobi solutions for continuous Gauss curvature and velocity components in a
parallel orthonormal frame. The construction permits stationary trajectories. -/
theorem exists_surface_jacobi_system [InnerProductSpace ℝ E] [CompleteSpace E]
    {k : ℝ → ℝ} {v : ℝ → E} (hT : 0 ≤ T) (hk : ContinuousOn k (Icc (-T) T))
    (hv : ContinuousOn v (Icc (-T) T)) (q : F →L[ℝ] E × E) :
    ∃ X Y : ℝ → F →L[ℝ] E, (∀ w, (X 0 w, Y 0 w) = q w) ∧
      (∀ w, ∀ t ∈ Icc (-T) T, HasDerivAt (fun r => X r w) (Y t w) t) ∧
      (∀ w, ∀ t ∈ Icc (-T) T, HasDerivAt (fun r => Y r w)
        (-(surfaceJacobiOperator (k t) (v t)) (X t w)) t) :=
  exists_graph_jacobi_system hT
    (continuous_surfaceJacobiOperator.comp_continuousOn (hk.prodMk hv)) q

end RemovableSingularityLean.LocalGeometry
