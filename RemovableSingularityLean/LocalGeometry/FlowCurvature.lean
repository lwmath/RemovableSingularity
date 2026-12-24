/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Tactic.Linarith

/-!
# Curvature coefficient of the Jacobi equation on a surface

§2. In a parallel orthonormal frame the curvature operator
annihilates the velocity and acts on transverse vectors by Gauss
curvature times squared speed. This formula includes zero velocity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric InnerProductSpace
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The surface coefficient in the equation X″ = −A X. -/
@[expose] noncomputable def surfaceJacobiOperator (k : ℝ) (v : F) : F →L[ℝ] F :=
  k • (‖v‖ ^ 2 • ContinuousLinearMap.id ℝ F - rankOne ℝ v v)

theorem surfaceJacobiOperator_velocity (k : ℝ) (v : F) :
    surfaceJacobiOperator k v v = 0 := by
  simp [surfaceJacobiOperator]

theorem surfaceJacobiOperator_transverse (k : ℝ) {v w : F} (h : ⟪v, w⟫ = 0) :
    surfaceJacobiOperator k v w = (k * ‖v‖ ^ 2) • w := by
  simp [surfaceJacobiOperator, h, mul_smul]

/-- A bound for the coefficient that needs no division by the speed. -/
theorem norm_surfaceJacobiOperator_le (k : ℝ) (v : F) :
    ‖surfaceJacobiOperator k v‖ ≤ |k| * ‖v‖ ^ 2 := by
  rw [surfaceJacobiOperator, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) ?_)
    (abs_nonneg _)
  intro w
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, rankOne_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm v w,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [mul_pow, sq_abs]
  nlinarith only [mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ⟪v, w⟫)]

/-- Dependence on curvature and velocity in operator norm, including at zero speed. -/
theorem continuous_surfaceJacobiOperator :
    Continuous (fun q : ℝ × F => surfaceJacobiOperator q.1 q.2) := by
  unfold surfaceJacobiOperator
  refine continuous_fst.smul (Continuous.sub (by fun_prop) ?_)
  simp only [rankOne_def']
  exact ((ContinuousLinearMap.toSpanSingletonLIE ℝ F).continuous.comp continuous_snd).clm_comp
    ((innerSL ℝ (E := F)).continuous.comp continuous_snd)

/-- Uniform convergence of curvature and velocity components on a
bounded family gives uniform convergence of the operator coefficients. -/
theorem tendstoUniformlyOn_surfaceJacobiOperator [ProperSpace F]
    {ι P : Type*} {l : Filter ι} {S : Set P} {k : ι → P → ℝ} {a : P → ℝ}
    {v : ι → P → F} {u : P → F} {b : ℝ}
    (hk : TendstoUniformlyOn k a l S) (hv : TendstoUniformlyOn v u l S)
    (hi : ∀ i, ∀ p ∈ S, |k i p| ≤ b ∧ ‖v i p‖ ≤ b)
    (h : ∀ p ∈ S, |a p| ≤ b ∧ ‖u p‖ ≤ b) :
    TendstoUniformlyOn (fun i p => surfaceJacobiOperator (k i p) (v i p))
      (fun p => surfaceJacobiOperator (a p) (u p)) l S := by
  have hu := (isCompact_closedBall (0 : ℝ × F) b).uniformContinuousOn_of_continuous
    continuous_surfaceJacobiOperator.continuousOn
  have hpair : TendstoUniformlyOn (fun i p => (k i p, v i p)) (fun p => (a p, u p)) l S :=
    fun d hd => ((hk.prodMk hv) d hd).diag_of_prod
  refine hu.comp_tendstoUniformlyOn_eventually (Eventually.of_forall fun i p hp => ?_)
    (fun p hp => ?_) hpair
  · simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      using hi i p hp
  · simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      using h p hp

end RemovableSingularityLean.LocalGeometry
