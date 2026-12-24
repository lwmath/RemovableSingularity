/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# An explicit periodic primitive for the angular coefficient

§5. The arctangent is the angle from
the rotated second vector to its image by the positive square root
of the Hessian. Its denominator stays positive. Differentiating gives
the zero-mean part of the reciprocal quadratic form without choosing
eigenvectors, including at a repeated eigenvalue.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

private theorem flux_phase_fraction {d b ρ τ : ℝ} (hd : 0 < d) (hr : 0 < ρ)
    (he : (τ - d) * d - b ^ 2 = ρ ^ 2) :
    1 / (1 + (-b / (d + ρ)) ^ 2) *
      ((-(2*d - τ) * (d + ρ) - -b * (-2*b + 0)) / (d + ρ) ^ 2) = ρ / d - 1 := by
  have hd' := add_pos hd hr
  have h : 0 < (d + ρ) ^ 2 + b ^ 2 := by positivity
  have hsum : 1 + (-b / (d + ρ)) ^ 2 = ((d + ρ) ^ 2 + b ^ 2) / (d + ρ) ^ 2 := by
    rw [add_div,div_self (by positivity),div_pow,neg_sq]
  rw [hsum,div_div_eq_mul_div]
  field_simp
  linear_combination (d + ρ) * he

theorem flux_phase_deriv {d b : ℝ → ℝ} {t τ ρ : ℝ}
    (hd : 0 < d t) (hr : 0 < ρ)
    (hd' : HasDerivAt d (-2*b t) t) (hb' : HasDerivAt b (2*d t - τ) t)
    (he : (τ - d t) * d t - b t ^ 2 = ρ ^ 2) :
    HasDerivAt (fun u => Real.arctan (-b u / (d u + ρ))) (ρ / d t - 1) t ∧
    HasDerivAt (fun u => Real.log (Real.sqrt (d u) / Real.sqrt ρ)) (-b t / d t) t := by
  constructor
  · rw [← flux_phase_fraction hd hr he]
    exact (hb'.neg.div (hd'.add (hasDerivAt_const _ ρ)) (add_pos hd hr).ne').arctan
  have h := ((hd'.sqrt hd.ne').div_const (Real.sqrt ρ)).log
    (div_pos (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr hr)).ne'
  convert h using 1
  have hp := Real.sqrt_pos.mpr hd
  have hq := Real.sqrt_pos.mpr hr
  field_simp
  rw [Real.sq_sqrt hd.le]

end RemovableSingularityLean.IntrinsicFlux
