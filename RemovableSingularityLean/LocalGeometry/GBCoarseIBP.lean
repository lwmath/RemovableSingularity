/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBMomentScale
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A localized test of a first derivative

For §2, transfer a derivative from a C¹ function to
a cutoff at its own scale. The estimate uses the size of the function
only on the support of the cutoff.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem graphbound_ibp {x : Plane} {s L K : ℝ} (hs : 0 < s) (hL : 0 ≤ L) (_hK : 0 ≤ K)
    {η F : Plane → ℝ} (hc : ContDiff ℝ 1 η) (hη : tsupport η ⊆ ball x (2 * s))
    (hd : ∀ y, ‖fderiv ℝ η y‖ ≤ L / s) (hF : ∀ y ∈ ball x (4 * s), ContDiffAt ℝ 1 F y)
    (hb : ∀ y ∈ ball x (2 * s), |F y| ≤ K * s) (i : Fin 2) :
    |∫ y in ball x (2 * s), η y * fderiv ℝ F y (e i)| ≤ 4 * Real.pi * L * K * s ^ 2 := by
  let B := ball x (2 * s)
  let C := closedBall x (2 * s)
  have he (y) (hy : y ∉ B) : η y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hη h))
  have hd0 (y) (hy : y ∉ B) : fderiv ℝ η y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hη (tsupport_fderiv_subset ℝ h)))
  have hsub : C ⊆ ball x (4 * s) := closedBall_subset_ball (by linarith)
  have hFc : ContinuousOn F C :=
    fun y hy => (hF y (hsub hy)).continuousAt.continuousWithinAt
  have hFd : ContinuousOn (fun y => fderiv ℝ F y (e i)) C := by
    intro y hy
    have h := (hF y (hsub hy)).fderiv_right (m := 0) (by decide)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hηd : ContinuousOn (fun y => fderiv ℝ η y (e i)) C :=
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  have hint {g : Plane → ℝ} (hg : ContinuousOn g C) (hz : ∀ y, y ∉ B → g y = 0) :
      Integrable g := by
    have hi : IntegrableOn g B :=
      (hg.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    exact hi.integrable_of_forall_notMem_eq_zero hz
  have he' : ∀ y, y ∉ B → η y * fderiv ℝ F y (e i) = 0 :=
    fun y hy => by rw [he y hy, zero_mul]
  have hd' : ∀ y, y ∉ B → fderiv ℝ η y (e i) * F y = 0 :=
    fun y hy => by rw [hd0 y hy]; simp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hint (hηd.mul hFc) hd') (hint (hc.continuous.continuousOn.mul hFd) he')
    (hint (hc.continuous.continuousOn.mul hFc) (fun y hy => by simp [he y hy]))
    (fun y _ => hc.differentiable one_ne_zero y)
    (fun y hy => (hF y (hsub (ball_subset_closedBall (hη hy)))).differentiableAt one_ne_zero)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he', h, abs_neg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hd', ← Real.norm_eq_abs]
  have hbound (y) (hy : y ∈ B) : ‖fderiv ℝ η y (e i) * F y‖ ≤ L * K := by
    rw [norm_mul, Real.norm_eq_abs (F y)]
    have hi := (fderiv ℝ η y).le_of_opNorm_le (hd y) (e i)
    rw [(e).orthonormal.1 i, mul_one] at hi
    refine (mul_le_mul hi (hb y hy) (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hs.ne']
  have ht := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_ball_lt_top hbound
  rw [graph_disk_area x (by positivity)] at ht
  linarith only [ht]

end RemovableSingularityLean.LocalGeometry
