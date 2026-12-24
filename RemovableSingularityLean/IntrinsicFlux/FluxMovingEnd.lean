/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Contribution of a moving endpoint

§5. On the shrinking oriented interval, joint continuity
bounds the error from freezing the integrand by an arbitrarily small
multiple of the interval length.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology Asymptotics MeasureTheory

theorem flux_moving_end {H : ℝ × ℝ → ℝ} {T : ℝ → ℝ} {θ m : ℝ}
    (hH : ∀ᶠ z in 𝓝 (T θ, θ), ContinuousAt H z) (ht : HasDerivAt T m θ) :
    HasDerivAt (fun φ => ∫ t in T θ..T φ, H (t, φ)) (H (T θ, θ) * m) θ := by
  let c := H (T θ, θ)
  have he : (fun φ => (∫ t in T θ..T φ, H (t, φ)) - c * (T φ - T θ)) =o[𝓝 θ]
      (fun φ => T φ - T θ) := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    have hε' : ∀ᶠ z in 𝓝 (T θ, θ), ‖H z - c‖ < ε := by
      simpa only [Metric.mem_ball, dist_eq_norm, c] using
        hH.self_of_nhds.eventually (Metric.ball_mem_nhds (H (T θ, θ)) hε)
    obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp (hH.and hε')
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    filter_upwards [hV, ht.continuousAt (isOpen_Ioo.mem_nhds hab)] with φ hφ hT
    have hh (t) (ht' : t ∈ uIcc (T θ) (T φ)) : ContinuousAt H (t, φ) ∧ ‖H (t, φ) - c‖ < ε :=
      h ⟨hsub (ordConnected_Ioo.uIcc_subset hab hT ht'), hφ⟩
    have hc : ContinuousOn (fun t => H (t, φ)) (uIcc (T θ) (T φ)) := fun t ht' =>
      ((hh t ht').1.comp (f := fun t => (t, φ))
        (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
    rw [Real.norm_eq_abs (T φ - T θ), mul_comm c, ← smul_eq_mul, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht' =>
      (hh t (Ioc_subset_Icc_self ht')).2.le
  have hd := (HasDerivAt.const_mul c (HasDerivAt.sub_const (T θ) ht)).isLittleO
  apply HasDerivAt.of_isLittleO
  simpa only [intervalIntegral.integral_same, sub_self, mul_zero, sub_zero, sub_add_sub_cancel, c]
    using (he.trans_isBigO ht.isBigO_sub).add hd

end RemovableSingularityLean.IntrinsicFlux
