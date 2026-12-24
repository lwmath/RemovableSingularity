/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Module

/-!
# Differentiation at fixed admitted fraction

§6. In the fraction variable the density is the kernel
times the ratio of the entering mass to the interpolated mass.
The same radial form occurs in both mass derivatives. It cancels
in the ratio and against the entry time in the kernel argument.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Form" => E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {k : ℝ → ℝ} {θ T y r : ℝ} {u : Bias}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

theorem band_fraction_density {m σ t : E3 → ℝ} {V H R Y : Form}
    (hm : ∀ᶠ z in 𝓝 x, 0 < m z) (hs : ∀ᶠ z in 𝓝 x, 0 < σ z)
    (ht : ∀ᶠ z in 𝓝 x, 0 < t z)
    (hv : HasFDerivAt (fun z => log (m z)) (V + θ • R) x)
    (hh : HasFDerivAt (fun z => log (σ z)) (H + θ • R) x)
    (hy : HasFDerivAt (fun z => log (t z)) (Y - R) x) (hk : ContDiff ℝ 1 k) :
    let U := fun z => -log (σ z * t z ^ θ)
    HasFDerivAt (fun z => k (U z) * (m z / σ z))
      ((m x / σ x) • (k (U x) • (V-H) - deriv k (U x) • (H + θ • Y))) x := by
  intro U
  have ha : HasFDerivAt U (-(H + θ • Y)) x := by
    have hu := (hh.add (hy.const_mul θ)).neg
    rw [show -(H + θ • R + θ • (Y-R)) = -(H + θ • Y) by module] at hu
    apply hu.congr_of_eventuallyEq
    filter_upwards [hs,ht] with z hz ht'
    unfold U
    rw [log_mul hz.ne' (rpow_pos_of_pos ht' θ).ne',log_rpow ht']
    rfl
  have hb : HasFDerivAt (fun z => m z / σ z) ((m x / σ x) • (V-H)) x := by
    have hu := (hv.sub hh).exp
    rw [add_sub_add_right_eq_sub] at hu
    have he (z) (hz : 0 < m z) (hs' : 0 < σ z) :
        exp (log (m z) - log (σ z)) = m z / σ z := by
      rw [exp_sub,exp_log hz,exp_log hs']
    simp only [Pi.sub_apply] at hu
    rw [he x hm.self_of_nhds hs.self_of_nhds] at hu
    apply hu.congr_of_eventuallyEq
    filter_upwards [hm,hs] with z hz hs'
    exact (he z hz hs').symm
  have hc := (((hk.differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt x ha).mul hb
  convert hc using 1
  · rfl
  simp only [Function.comp_apply]
  module

end RemovableSingularityLean.Weights
