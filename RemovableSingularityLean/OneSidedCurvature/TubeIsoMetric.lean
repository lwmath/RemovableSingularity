/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
public import Mathlib.Analysis.InnerProductSpace.Dual
import RemovableSingularityLean.LocalGeometry.JOEstimates
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.OneSidedCurvature.TubeTraceMove
import Mathlib.Tactic.NormNum

/-!
# The vertical Hessian as a linear operator

Use the Riesz isometry to pass from the bilinear bounds to the
operator norm and to control the change between aligned unit normals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric InnerProductSpace LocalGeometry
open scoped RealInnerProductSpace ContDiff

/-- Riesz representative of the vertical Hessian. -/
@[expose] noncomputable def tubeMetric (F : E3 → E3 → ℝ) (x n : E3) : E3 →L[ℝ] E3 :=
  (toDual ℝ E3).symm.toContinuousLinearMap.comp (joP F (x,n))

theorem tube_metric_inner (F : E3 → E3 → ℝ) (x n v w : E3) :
    ⟪tubeMetric F x n v,w⟫ = joP F (x,n) v w :=
  toDual_symm_apply

private theorem tube_metric_norm {R : E3 →L[ℝ] E3} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, |⟪R v,w⟫| ≤ C * ‖v‖ * ‖w‖) : ‖R‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  rw [← (toDual ℝ E3).norm_map (R v)]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg v)) fun w => ?_
  rw [Real.norm_eq_abs]
  exact h v w

/-- Symmetry, the radial kernel and uniform operator bounds in the half ball. -/
theorem tube_metric {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      tubeChordBounds F J₀ → ∀ {x n N : E3}, x ∈ closedBall 0 (1 / 2) →
      ‖n‖ = 1 → ‖N‖ = 1 → 0 ≤ ⟪n,N⟫ →
      let R := tubeMetric F x n
      let A := tubeMetric F x N
      R n = 0 ∧ (∀ v w, ⟪R v,w⟫ = ⟪v,R w⟫) ∧ ‖R‖ ≤ K ∧ ‖A‖ ≤ K ∧
        ‖A - R‖ ≤ K * ‖n - N‖ := by
  obtain ⟨C,_,hm⟩ := tube_trace_move_uniform hJ₀
  let K := max J₀ C
  have hK : 0 < K := hJ₀.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro F hh hf hjet x n N hx hn hN ha R A
  have hx' : x ∈ ball (0 : E3) 1 := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
  have hg (z : E3) (hz : ‖z‖ = 1) : ContDiffAt ℝ 3 (Function.uncurry F) (x,z) :=
    hf x hx' z (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))
  have hbound (z : E3) (hz : ‖z‖ = 1) : ‖tubeMetric F x z‖ ≤ K := by
    refine tube_metric_norm hK.le fun v w => ?_
    rw [tube_metric_inner]
    have hb := (hjet x hx z (by rw [hz]; exact ⟨by norm_num,le_rfl⟩)).2.1
    exact joP_bound (hg z hz) (hb.trans (le_max_left _ _)) v w
  refine ⟨?_,?_,hbound n hn,hbound N hN,?_⟩
  · apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left]
    exact (tube_metric_inner F x n n w).trans (joP_radial (hg n hn) (hh x hx') w).1
  · intro v w
    dsimp only [R]
    rw [tube_metric_inner, real_inner_comm, tube_metric_inner, joP_symmetric (hg n hn)]
  · refine tube_metric_norm (mul_nonneg hK.le (norm_nonneg _)) fun v w => ?_
    dsimp only [A, R]
    rw [sub_apply, inner_sub_left, tube_metric_inner,
      tube_metric_inner, abs_sub_comm]
    have h := (hm hf hjet hx hx hn hN ha).2 v w
    rw [sub_self, norm_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right J₀ C) (norm_nonneg _))
        (norm_nonneg _)) (norm_nonneg _))

end RemovableSingularityLean.OneSidedCurvature
