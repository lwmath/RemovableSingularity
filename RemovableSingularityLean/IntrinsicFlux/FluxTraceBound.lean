/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTrace
public import RemovableSingularityLean.IntrinsicFlux.FluxEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Absorbing the inner trace in the radial energy

§5. When the ray reaches the doubled core, the initial
trace is controlled by the energy on the comparison interval.
The constant is uniform in the center, angle and terminal time.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory Filter
open scoped ENNReal

open scoped NNReal

theorem flux_trace_bound {l T C : ℝ} {j m f q : ℝ → ℝ} {L : ℝ≥0}
    (hl : 0 < l) (ht : 2*l ≤ T)
    (hj : ∀ t ∈ Icc l T, HasDerivAt j (m t) t)
    (hm : ∀ t ∈ Icc l T, 0 < m t) (hn : ∀ t ∈ Icc l T, 0 ≤ j t)
    (hf : LipschitzOnWith L f (Icc l T)) (hq : ContinuousOn q (Icc l T))
    (hC : 0 ≤ C) (hc : ∀ t ∈ Icc l (2*l), 2 * f t ^ 2 / l ^ 2 ≤ C * (1 + q t ^ 2) * f t ^ 2) :
    let E := fun t => j t * ((deriv f t)^2 + (1 + q t ^ 2) * f t ^ 2)
    IntervalIntegrable E volume l T ∧ f l ^ 2 * (j l / l) ≤ (1 + C) * ∫ t in l..T, E t := by
  intro E
  have ha : l ≤ 2*l := by linarith only [hl]
  have hb := ha.trans ht
  have hi : Icc l (2*l) ⊆ Icc l T := Icc_subset_Icc_right ht
  have hjc : ContinuousOn j (Icc l T) := fun t h => (hj t h).continuousAt.continuousWithinAt
  have hm' : MonotoneOn j (Icc l T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := m) (convex_Icc l T) hjc
      (fun t h => (hj t (interior_subset h)).hasDerivWithinAt)
      (fun t h => (hm t (interior_subset h)).le)
  have hD := flux_radial_integrable hb hf
  have hv : ContinuousOn (fun t => (1 + q t^2) * f t^2) (Icc l T) :=
    (continuousOn_const.add (hq.pow 2)).mul (hf.continuousOn.pow 2)
  have he : IntervalIntegrable E volume l T :=
    (hD.add (hv.intervalIntegrable_of_Icc hb)).continuousOn_mul (by rwa [uIcc_of_le hb])
  refine ⟨he,?_⟩
  have hfa := hf.mono hi
  have htr := flux_trace hl (hjc.mono hi) (hn l (left_mem_Icc.mpr hb)) (hm'.mono hi) hfa
  have hv' : ContinuousOn (fun t => 2 * f t ^ 2 / l ^ 2) (Icc l (2*l)) :=
    (continuousOn_const.mul (hfa.continuousOn.pow 2)).div_const _
  have hx := ((hv'.intervalIntegrable_of_Icc (μ := volume) ha).add
    (flux_radial_integrable ha hfa)).continuousOn_mul
    (show ContinuousOn j (uIcc l (2*l)) by rw [uIcc_of_le ha]; exact hjc.mono hi)
  have he' : IntervalIntegrable E volume l (2*l) := he.mono_set (by
    rw [uIcc_of_le ha,uIcc_of_le hb]; exact hi)
  have hmono := intervalIntegral.integral_mono_interval le_rfl ha ht (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    exact mul_nonneg (hn t (Ioc_subset_Icc_self h)) (by positivity)) he
  refine htr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1+C)))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ha hx (he'.const_mul _) ?_
  intro t h
  change j t * _ ≤ (1 + C) * (j t * _)
  rw [mul_left_comm (1+C)]
  apply mul_le_mul_of_nonneg_left _ (hn t (hi h))
  linarith only [hc t h, mul_nonneg hC (sq_nonneg (deriv f t)),
    mul_nonneg (by positivity : 0 ≤ 1 + q t^2) (sq_nonneg (f t))]

end RemovableSingularityLean.IntrinsicFlux
