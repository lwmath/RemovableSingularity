/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Zero mean of the periodic primitive

After interchanging the two integrals, periodicity makes the inner
integral independent of the translation. The remaining scalar weight
integrates to zero over the period.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped Real

theorem flux_primitive_mean {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : ℝ → Y} (hc : Continuous f) (hp : Function.Periodic f (2*π)) :
    (∫ u in (0:ℝ)..2*π, (2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, (t-π) • f (u+t)) = 0 := by
  have hw : (∫ t in (0:ℝ)..2*π, t-π) = 0 := by
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => π)
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have ht (t : ℝ) : (∫ u in (0:ℝ)..2*π, f (u+t)) = ∫ u in (0:ℝ)..2*π, f u := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π),
      hp.intervalIntegral_add_eq t 0,zero_add]
  have hi : IntegrableOn (Function.uncurry fun u t : ℝ => (t-π) • f (u+t))
      (uIoc 0 (2*π) ×ˢ uIoc 0 (2*π)) := by
    have h : Continuous (Function.uncurry fun u t : ℝ => (t-π) • f (u+t)) :=
      (continuous_snd.sub continuous_const).smul (hc.comp (continuous_fst.add continuous_snd))
    exact (h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral.integral_smul,intervalIntegral_intervalIntegral_swap hi]
  simp_rw [intervalIntegral.integral_smul,ht]
  rw [intervalIntegral.integral_smul_const,hw,zero_smul,smul_zero]

end RemovableSingularityLean.IntrinsicFlux
