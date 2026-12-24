/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentExpVelocity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Injectivity on a uniform disk in a tangent graph

§2. A bound on the Hessian gives a quadratic
two-point error for the exponential map in tangent graph coordinates.
The estimate is uniform over all geodesics that stay in the chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {z y : ℝ → E × E} {t : ℝ} {v w : E} {r H R : ℝ}

local notation "I" => Icc (0 : ℝ) 1

/-- Uniform error in the velocity difference, including at a stationary ray.
The smallness condition absorbs the error at the time of maximal discrepancy. -/
theorem norm_sub_graph_velocity_sub_le
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) (h0 : fderiv ℝ u 0 = 0)
    (hh : ∀ x ∈ ball 0 R, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H)
    (hsmall : r * H ≤ 1 / 4) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hz : z 0 = (0, v) ∧ IsIntegralCurveOn z (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z s).1 ∈ ball 0 R)
    (hy : y 0 = (0, w) ∧ IsIntegralCurveOn y (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (y s).1 ∈ ball 0 R)
    (ht : t ∈ I) :
    ‖((z t).2 - (y t).2) - (v - w)‖ ≤ 10 * (r * H) ^ 2 * ‖v - w‖ := by
  let V := fun s => (z s).2 - (y s).2
  have hc : ContinuousOn (fun s => ‖V s‖) I :=
    (hz.2.1.continuousOn.snd.sub hy.2.1.continuousOn.snd).norm
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hd : ∀ x ∈ I, ‖V x‖ ≤ ‖V s‖ := fun _ h => hmax h
  have he {x : ℝ} (hx : x ∈ I) :=
    norm_sub_graph_velocity_sub_le_of_bound hu h0 hh hv hw hz hy hd hx
  have hr := (norm_nonneg _).trans hv
  have hH := (norm_nonneg (fderiv ℝ (fderiv ℝ u) (z t).1)).trans (hh _ (hz.2.2 t ht))
  have hs' : 5 * (r * H) ^ 2 ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hr hH) hsmall 2
    linarith only [h]
  have hbound : ‖V s‖ ≤ 2 * ‖v - w‖ := by
    have h : ‖V s - (v - w)‖ ≤ 1 / 2 * ‖V s‖ :=
      (he hs).trans (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))
    linarith only [h, norm_le_norm_sub_add (V s) (v - w)]
  exact (he ht).trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring))

/-- The exponential map in tangent graph coordinates differs from the identity
by a function with Lipschitz constant at most 10 (r H)². This two-point estimate
requires no differentiability of the chosen solutions in their initial velocity. -/
theorem norm_sub_graph_exp_sub_le
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) (h0 : fderiv ℝ u 0 = 0)
    (hh : ∀ x ∈ ball 0 R, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H)
    (hsmall : r * H ≤ 1 / 4) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hz : z 0 = (0, v) ∧ IsIntegralCurveOn z (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z s).1 ∈ ball 0 R)
    (hy : y 0 = (0, w) ∧ IsIntegralCurveOn y (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (y s).1 ∈ ball 0 R) :
    ‖((z 1).1 - (y 1).1) - (v - w)‖ ≤ 10 * (r * H) ^ 2 * ‖v - w‖ := by
  have hd (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun x => ((z x).1 - (y x).1) - x • (v - w))
        (((z s).2 - (y s).2) - (v - w)) I s := by
    refine ((hasDerivWithinAt_graph_position_sub (hz.2.1 s hs) (hy.2.1 s hs)).sub
      ((hasDerivAt_id' s).smul_const (v - w)).hasDerivWithinAt).congr_deriv ?_
    rw [one_smul]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd
    (fun s hs => norm_sub_graph_velocity_sub_le hu h0 hh hsmall hv hw hz hy
      (Ico_subset_Icc_self hs))
  simpa only [one_smul, zero_smul, hz.1, hy.1, sub_zero] using h

/-- Uniform injectivity on a disk of initial velocities. The solutions need
only stay in the graph chart for times in the closed unit interval. -/
theorem injOn_graph_exp {z : E → ℝ → E × E}
    (hu : ContDiffOn ℝ 2 u (ball 0 R)) (h0 : fderiv ℝ u 0 = 0)
    (hh : ∀ x ∈ ball 0 R, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H)
    (hsmall : r * H ≤ 1 / 4)
    (hz : ∀ v ∈ ball 0 r, z v 0 = (0, v) ∧ IsIntegralCurveOn (z v) (fun _ => graphSpray u) I ∧
      ∀ s ∈ I, (z v s).1 ∈ ball 0 R) :
    InjOn (fun v => (z v 1).1) (ball 0 r) := by
  intro v hv w hw he
  have hv' := (mem_ball_zero_iff.mp hv).le
  have hw' := (mem_ball_zero_iff.mp hw).le
  have h := norm_sub_graph_exp_sub_le hu h0 hh hsmall hv' hw' (hz v hv) (hz w hw)
  change (z v 1).1 = (z w 1).1 at he
  rw [he, sub_self, zero_sub, norm_neg] at h
  have hR := (hz v hv).2.2 0 (left_mem_Icc.mpr zero_le_one)
  have hH := (norm_nonneg (fderiv ℝ (fderiv ℝ u) (z v 0).1)).trans (hh _ hR)
  have hr := (norm_nonneg _).trans hv'
  have hs : 10 * (r * H) ^ 2 < 1 := by
    linarith only [pow_le_pow_left₀ (mul_nonneg hr hH) hsmall 2]
  by_contra hne
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hs)

end RemovableSingularityLean.LocalGeometry
