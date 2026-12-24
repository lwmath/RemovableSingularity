/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTrace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature trace at the last minimizing time

§5. On a short terminal interval, freeze both the curvature
and the polar density at the endpoint. The test only needs to be Lipschitz.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped NNReal

private theorem flux_terminal_step {r T c t J w : ℝ} (ht : t ∈ Icc (T-r) T)
    (hc : 0 ≤ c) (hcr : r*c ≤ 1) (hJ : 0 ≤ J) (hw : J ≤ 2*w) (y g : ℝ) :
    J * c^2 * (1 * (y*y) + (t - (T-r)) * (g*y + y*g)) ≤
      4 * (w * (g^2 + c^2 * y^2)) := by
  have hh : ((t-(T-r))*c)^2 ≤ 1 := by
    refine (sq_le_sq' (show -(1 : ℝ) ≤ (t-(T-r))*c by
      exact le_trans (by norm_num) (mul_nonneg (sub_nonneg.mpr ht.1) hc))
      ((mul_le_mul_of_nonneg_right (by linarith only [ht.2] : t-(T-r) ≤ r) hc).trans hcr)).trans_eq
      (by norm_num)
  have he : c^2 * (1 * (y*y) + (t - (T-r)) * (g*y + y*g)) ≤
      2 * (g^2 + c^2 * y^2) := by
    linarith only [sq_nonneg (c*y - (t-(T-r))*c*g),
      mul_le_mul_of_nonneg_right hh (sq_nonneg g),sq_nonneg g]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he hJ).trans ?_
  exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 2 * (g^2 + c^2 * y^2))).trans_eq
    (by ring)

theorem flux_terminal_trace {j f : ℝ → ℝ} {T r c : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hc : 0 ≤ c) (hcr : r*c ≤ 1)
    (hj : ContinuousOn j (Icc (T-r) T)) (hn : 0 ≤ j T)
    (hw : ∀ t ∈ Icc (T-r) T, j T ≤ 2 * j t)
    (hf : LipschitzOnWith L f (Icc (T-r) T)) :
    r * (f T ^ 2 * c ^ 2 * j T) ≤
      4 * ∫ t in T-r..T, j t * (deriv f t ^ 2 + c ^ 2 * f t ^ 2) := by
  have ht := sub_le_self T hr.le
  let Y := fun t => j T * c^2 * ((t - (T-r)) * (f t * f t))
  have hfc : AbsolutelyContinuousOnInterval f (T-r) T :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le ht]; exact hf)
  have hlin : LipschitzWith 1 (fun t : ℝ => t - (T-r)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
  have hY : AbsolutelyContinuousOnInterval Y (T-r) T :=
    (hlin.lipschitzOnWith.absolutelyContinuousOnInterval.mul (hfc.mul hfc)).const_mul _
  have hv : ContinuousOn (fun t => c ^ 2 * f t ^ 2) (Icc (T-r) T) :=
    continuousOn_const.mul (hf.continuousOn.pow 2)
  have hi := ((flux_radial_integrable ht hf).add (hv.intervalIntegrable_of_Icc ht)).continuousOn_mul
    (show ContinuousOn j (uIcc (T-r) T) by rwa [uIcc_of_le ht])
  have hbase : (∫ t in T-r..T, deriv Y t) = r * (f T ^ 2 * c ^ 2 * j T) := by
    rw [hY.integral_deriv_eq_sub]
    unfold Y
    ring
  rw [← hbase,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae_restrict ht hY.intervalIntegrable_deriv (hi.const_mul 4)
  rw [Filter.EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hfc.ae_differentiableAt] with t hd h
  have hd' := (hd (by rwa [uIcc_of_le ht])).hasDerivAt
  have hder := (((hasDerivAt_id' t).sub_const (T-r)).mul
    (hd'.mul hd')).const_mul (j T * c^2)
  change deriv Y t ≤ _
  rw [show deriv Y t = _ from hder.deriv]
  exact flux_terminal_step h hc hcr hn (hw t h) (f t) (deriv f t)

end RemovableSingularityLean.IntrinsicFlux
