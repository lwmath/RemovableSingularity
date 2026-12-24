/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaled trace on a radial annulus

§5. Freeze the nondecreasing Jacobi weight at the inner endpoint.
The linear factor vanishes at the outer endpoint, and the product rule
only differentiates the test and the linear factor.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped NNReal

private theorem flux_trace_step {l t a b : ℝ} (hl : 0 < l) (ht : t ∈ Icc l (2 * l))
    (ha : 0 ≤ a) (hab : a ≤ b) (y g : ℝ) :
    a / l ^ 2 * (1 * (y * y) + (t - 2 * l) * (g * y + y * g)) ≤
      b * (2 * y ^ 2 / l ^ 2 + g ^ 2) := by
  have hh : (t - 2 * l) ^ 2 ≤ l ^ 2 := sq_le_sq' (by linarith only [ht.1])
    (by linarith only [ht.2,hl])
  have he : 1 * (y * y) + (t - 2 * l) * (g * y + y * g) ≤ 2 * y ^ 2 + l ^ 2 * g ^ 2 := by
    linarith only [sq_nonneg (y - (t - 2 * l) * g),mul_le_mul_of_nonneg_right hh (sq_nonneg g)]
  refine (mul_le_mul_of_nonneg_left he (div_nonneg ha (sq_nonneg l))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hab (by positivity))
  exact le_of_eq (by field_simp)

theorem flux_radial_integrable {l T : ℝ} {f : ℝ → ℝ} {L : ℝ≥0}
    (hlt : l ≤ T) (hf : LipschitzOnWith L f (Icc l T)) :
    IntervalIntegrable (fun t => (deriv f t) ^ 2) volume l T := by
  have hc : AbsolutelyContinuousOnInterval f l T :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le hlt]; exact hf)
  have hd : IntegrableOn (deriv f) (Ioo l T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt).mp hc.intervalIntegrable_deriv
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt]
  simp only [sq]
  refine Integrable.mul_bdd (c := L) hd hd.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hf

theorem flux_trace {l : ℝ} {j f : ℝ → ℝ} {L : ℝ≥0} (hl : 0 < l)
    (hj : ContinuousOn j (Icc l (2 * l))) (hn : 0 ≤ j l)
    (hm : MonotoneOn j (Icc l (2 * l))) (hf : LipschitzOnWith L f (Icc l (2 * l))) :
    f l ^ 2 * (j l / l) ≤ ∫ t in l..2 * l, j t * (2 * f t ^ 2 / l ^ 2 + deriv f t ^ 2) := by
  have hlt : l ≤ 2 * l := by linarith only [hl]
  let Y := fun t => j l / l ^ 2 * ((t - 2 * l) * (f t * f t))
  have hc : AbsolutelyContinuousOnInterval f l (2 * l) :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le hlt]; exact hf)
  have hlin : LipschitzWith 1 (fun t : ℝ => t - 2 * l) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
  have hY : AbsolutelyContinuousOnInterval Y l (2 * l) :=
    (hlin.lipschitzOnWith.absolutelyContinuousOnInterval.mul (hc.mul hc)).const_mul _
  have hs := flux_radial_integrable hlt hf
  have hv : ContinuousOn (fun t => 2 * f t ^ 2 / l ^ 2) (Icc l (2 * l)) :=
    (continuousOn_const.mul (hf.continuousOn.pow 2)).div_const _
  have hi := ((hv.intervalIntegrable_of_Icc (μ := volume) hlt).add hs).continuousOn_mul
    (show ContinuousOn j (uIcc l (2 * l)) by rwa [uIcc_of_le hlt])
  have hbase : (∫ t in l..2 * l, deriv Y t) = f l ^ 2 * (j l / l) := by
    rw [hY.integral_deriv_eq_sub]
    unfold Y
    field_simp
    ring
  rw [← hbase]
  apply intervalIntegral.integral_mono_ae_restrict hlt hY.intervalIntegrable_deriv hi
  rw [Filter.EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hc.ae_differentiableAt] with t hd ht
  have hd' := (hd (by rwa [uIcc_of_le hlt])).hasDerivAt
  have hder := (((hasDerivAt_id' t).sub_const (2 * l)).mul
    (hd'.mul hd')).const_mul (j l / l ^ 2)
  change deriv Y t ≤ _
  rw [show deriv Y t = _ from hder.deriv]
  exact flux_trace_step hl ht hn (hm (left_mem_Icc.mpr hlt) ht ht.1) (f t) (deriv f t)

end RemovableSingularityLean.IntrinsicFlux
