/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A primitive for a periodic function minus its mean

§5. Translating the interval moves the shift to its endpoints.
The fundamental theorem of calculus then differentiates the weighted
integral using only continuity of the periodic function.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open MeasureTheory
open scoped Real

theorem flux_periodic_primitive {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : ℝ → Y} (hc : Continuous f) (hp : Function.Periodic f (2*π)) (s : ℝ) :
    HasDerivAt (fun u => (2*π)⁻¹ • ∫ t in (0 : ℝ)..2*π, (t-π) • f (u+t))
      (f s - (2*π)⁻¹ • ∫ t in (0 : ℝ)..2*π, f t) s := by
  let g := fun t => t • f t
  let m := ∫ t in (0 : ℝ)..2*π, f t
  have hg : Continuous g := continuous_id.smul hc
  have he (u : ℝ) : (∫ t in (0 : ℝ)..2*π, (t-π) • f (u+t)) =
      (∫ t in u..u+2*π, g t) - (u+π) • m := by
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 2*π)
      (fun r => g r - (u+π) • f r) u
    have hmf : Continuous (fun r => (u+π) • f r) := continuous_const.smul hc
    rw [add_zero, intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      (hmf.intervalIntegrable _ _), intervalIntegral.integral_smul,
      hp.intervalIntegral_add_eq u 0, zero_add] at h
    refine Eq.trans ?_ h
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [g]
    rw [← sub_smul, add_sub_add_left_eq_sub]
  have hd : HasDerivAt (fun u => ∫ t in u..u+2*π, g t) ((2*π) • f s) s := by
    have h := (intervalIntegral.integral_hasFDerivAt (hg.intervalIntegrable s (s+2*π))
      (hg.stronglyMeasurableAtFilter _ _) (hg.stronglyMeasurableAtFilter _ _)
      hg.continuousAt hg.continuousAt).comp_hasDerivAt (f := fun u => (u,u+2*π)) s
        ((hasDerivAt_id' s).prodMk ((hasDerivAt_id' s).add_const (2*π)))
    change HasDerivAt (fun u => ∫ t in u..u+2*π, g t) ((1 : ℝ) • g (s+2*π) - (1 : ℝ) • g s) s at h
    simpa only [one_smul, g, hp s, ← sub_smul, add_sub_cancel_left] using h
  have hlin := ((hasDerivAt_id' s).add_const π).smul_const m
  have hder := (hd.sub hlin).const_smul (2*π)⁻¹
  rw [one_smul, smul_sub _ _ m, inv_smul_smul₀ (mul_pos zero_lt_two Real.pi_pos).ne'] at hder
  simp only [he]
  exact hder

end RemovableSingularityLean.IntrinsicFlux
