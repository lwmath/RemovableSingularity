/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar divergence and curl in the first test

§7. Retain the signed Jacobian with a constant coefficient.
For a rank-one matrix it vanishes pointwise, giving the symbol bound.
For derivatives of a field it cancels after integration.
-/

public section

namespace RemovableSingularityLean.Weights

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem band_moment_column {ν K b d p q J T U : ℝ}
    (hν : 0 < ν) (hK : 0 < K) (hb : |b| ≤ K) (hd : |d| ≤ K) (hd' : ν ≤ d)
    (h : ν * (p^2+q^2) + d*J ≤ p*T + p*(b*U) + q*(d*U)) :
    ν^3 * (p^2+q^2) + 2*ν^2*K*J ≤ K * (2*T^2 + 3*K^2*U^2) := by
  have hd₀ := hν.trans_le hd'
  have hb' : (b*U)^2 ≤ K^2*U^2 := by
    rw [mul_pow,← sq_abs b]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _)
  have hd'' : (d*U)^2 ≤ K^2*U^2 := by
    rw [mul_pow,← sq_abs d]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 2) (sq_nonneg _)
  have he : ν^2 * (p^2+q^2) + 2*ν*d*J ≤ 2*T^2 + 3*K^2*U^2 := by
    linarith only [mul_le_mul_of_nonneg_left h hν.le,
      sq_nonneg (ν*p - 2*T),sq_nonneg (ν*p - 2*b*U),sq_nonneg (ν*q - d*U),hb',hd'']
  apply (mul_le_mul_iff_right₀ hd₀).mp
  have h₁ := mul_le_mul_of_nonneg_right ((le_abs_self d).trans hd)
    (by positivity : 0 ≤ ν^3 * (p^2+q^2))
  have h₂ := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ K * (2*T^2 + 3*K^2*U^2))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he (mul_pos hν hK).le]

/-- Index one is the derivative direction and index two the component.
The coefficient of the Jacobian depends only on the ellipticity bounds. -/
theorem band_moment_div_curl {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K)
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, |A i j| ≤ K)
    (hell : ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A i j * w i * w j)
    (p q r t : ℝ) :
    let T := A 0 0*p + A 0 1*r + (A 1 0*q + A 1 1*t)
    let U := q-r
    let J := p*t-q*r
    ν^3 * (p^2+q^2+r^2+t^2) + 4*ν^2*K*J ≤ 2*K * (2*T^2 + 3*K^2*U^2) := by
  intro T U J
  have he (u v : ℝ) : ν * (u^2+v^2) ≤ A 0 0*u*u + A 0 1*u*v + (A 1 0*v*u + A 1 1*v*v) := by
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hell !₂[u, v]
  have hd : ν ≤ A 1 1 := by simpa using he 0 1
  have ha' : ν ≤ A 0 0 := by simpa using he 1 0
  have h₁ := band_moment_column (p := p) (q := q) (J := J) (T := T) (U := U)
    hν hK (ha 0 1) (ha 1 1) hd (by unfold J T U; linarith only [he p q])
  have h₂ := band_moment_column (p := t) (q := r) (J := J) (T := T) (U := -U)
    hν hK (ha 1 0) (ha 0 0) ha' (by unfold J T U; linarith only [he r t])
  linarith only [h₁,h₂]

theorem band_moment_symbol {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K)
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, |A i j| ≤ K)
    (hell : ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A i j * w i * w j)
    (ξ w : Plane) :
    ν^3 * (‖ξ‖^2 * ‖w‖^2) ≤ 2*K *
      (2*(∑ i, ∑ j, A i j * ξ i * w j)^2 + 3*K^2*(ξ 1*w 0 - ξ 0*w 1)^2) := by
  have h := band_moment_div_curl hν hK ha hell (ξ 0*w 0) (ξ 1*w 0) (ξ 0*w 1) (ξ 1*w 1)
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  convert h using 1 <;> ring

end RemovableSingularityLean.Weights
