/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OrderedLine.Crossing
import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# An antiderivative between successive entries

§6. In logarithmic mass and length coordinates
the primitive only depends on their affine combination. Choose
the integration constant at the upper end of the kernel support.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology ContDiff Interval

@[expose] noncomputable def bandPrimitive (k : ℝ → ℝ) (b u : ℝ) : ℝ :=
  ∫ v in b..u, 1 - cumulative k v

theorem band_primitive_deriv {k : ℝ → ℝ} (hi : Integrable k) (b u : ℝ) :
    HasDerivAt (bandPrimitive k b) (1 - cumulative k u) u := by
  have hc : Continuous (fun v => 1 - cumulative k v) :=
    continuous_const.sub (continuous_cumulative hi)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem band_primitive_zero {k : ℝ → ℝ} {b u : ℝ} (hs : Function.support k ⊆ Iic b)
    (hone : ∫ v, k v = 1) (hu : b ≤ u) : bandPrimitive k b u = 0 := by
  unfold bandPrimitive
  rw [← intervalIntegral.integral_zero (a := b) (b := u) (μ := volume) (E := ℝ)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu]
  intro t ht
  apply sub_eq_zero.mpr
  exact ((setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv =>
    Classical.byContradiction fun hn => hv ((hs hn).trans ht.1)).trans hone).symm

theorem band_primitive_length {k : ℝ → ℝ} (hi : Integrable k) (b θ : ℝ)
    {σ t : ℝ} (hm : 0 < σ) (ht : 0 < t) :
    HasDerivAt (fun r => bandPrimitive k b (-log (σ * r ^ θ)))
      (θ * ((cumulative k (-log (σ * t ^ θ)) - 1) / t)) t := by
  have hd := (((Real.hasDerivAt_log ht.ne').const_mul θ).const_add (log σ)).neg
  have hh := (band_primitive_deriv hi b (-(log σ + θ * log t))).comp t hd
  have he : θ * ((cumulative k (-log (σ * t ^ θ)) - 1) / t) =
      (1 - cumulative k (-(log σ + θ * log t))) * -(θ * t⁻¹) := by
    rw [log_mul hm.ne' (rpow_pos_of_pos ht _).ne',log_rpow ht]
    ring
  rw [he]
  refine hh.congr_of_eventuallyEq ?_
  · filter_upwards [lt_mem_nhds ht] with r hr
    simp only [Function.comp_apply,Pi.neg_apply,log_mul hm.ne' (rpow_pos_of_pos hr _).ne',log_rpow hr]

end RemovableSingularityLean.Weights
