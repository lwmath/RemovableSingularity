/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allocation of the derivative energy

§7. Half of the coercivity pays for the differentiated flux
and half remains for the integrated Jacobian estimate. The two
constants are fixed before the divergence, curl and radius are chosen.
-/

public section

namespace RemovableSingularityLean.Weights

private theorem band_curl_energy_trace {K A s d p q r t y : ℝ} (hA : 0 < A)
    (hd : A*(p+r) + A*(q+t) = -A*d)
    (hr : (s*r)^2 ≤ 16*K^2*y^2) (ht : (s*t)^2 ≤ 16*K^2*y^2) :
    s^2*(p+q)^2 ≤ 3*s^2*d^2 + 96*K^2*y^2 := by
  have hp : p+q = -(d+r+t) := mul_left_cancel₀ hA.ne' (by linarith only [hd])
  rw [hp,neg_sq]
  linarith only [hr,ht,sq_nonneg (s*d-s*r),sq_nonneg (s*d-s*t),sq_nonneg (s*r-s*t)]

private theorem band_curl_energy_coercive {ν K A : ℝ} (hν : 0 < ν) (hK : 0 < K) (hA : 0 < A)
    {s d E B y p q r t a z u v : ℝ}
    (hd : A*(p+r) + A*(q+t) = -A*d)
    (hr : (s*r)^2 ≤ 16*K^2*y^2) (ht : (s*t)^2 ≤ 16*K^2*y^2)
    (hu : s^2*u^2 ≤ 16*y^2) (hv : s^2*v^2 ≤ 16*y^2)
    (hf : ν^3 * (a^2+z^2) ≤ 2*K * (2*(p+q)^2 + 3*K^2*E^2) +
      ν^3 * (u^2+v^2) + 4*ν^2*K*B) :
    ν^3 * (s^2*(a^2+z^2)) ≤ (12*K+390*K^3+32*ν^3)*(s^2*(d^2+E^2)+y^2) +
      4*ν^2*K*(s^2*B) := by
  have h₀ : ν^3 * (s^2*(a^2+z^2)) ≤ 12*K*(s^2*d^2) + 6*K^3*(s^2*E^2) +
      (384*K^3+32*ν^3)*y^2 + 4*ν^2*K*(s^2*B) := by
    linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg s),
      mul_le_mul_of_nonneg_left (band_curl_energy_trace hA hd hr ht) (by positivity : 0 ≤ 4*K),
      mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity : 0 ≤ ν^3)]
  have hd' : s^2*d^2 ≤ s^2*(d^2+E^2)+y^2 := by
    rw [mul_add]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hE' : s^2*E^2 ≤ s^2*(d^2+E^2)+y^2 := by
    rw [mul_add]
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hy : y^2 ≤ s^2*(d^2+E^2)+y^2 := le_add_of_nonneg_left (by positivity)
  linarith only [h₀,mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 12*K),
    mul_le_mul_of_nonneg_left hE' (by positivity : 0 ≤ 6*K^3),
    mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 384*K^3+32*ν^3)]

theorem band_curl_energy_estimate {ν K A : ℝ} (hν : 0 < ν) (hK : 0 < K) (hA : 0 < A) :
    ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧ ∀ {s d E B y p q r t a z u v a' z' : ℝ},
      A*(p+r) + A*(q+t) = -A*d →
      (s*r)^2 ≤ 16*K^2*y^2 → (s*t)^2 ≤ 16*K^2*y^2 →
      s^2*u^2 ≤ 16*y^2 → s^2*v^2 ≤ 16*y^2 →
      s^2*a'^2 ≤ A^2*K^2*(2*(s^2*a^2)+32*y^2) →
      s^2*z'^2 ≤ A^2*K^2*(2*(s^2*z^2)+32*y^2) →
      ν^3 * (a^2+z^2) ≤ 2*K * (2*(p+q)^2 + 3*K^2*E^2) +
        ν^3 * (u^2+v^2) + 4*ν^2*K*B →
      s^2*(a'^2+z'^2) ≤ C*(s^2*(d^2+E^2)+y^2) +
        Λ*(4*ν^2*K*(s^2*B) - ν^3/2*(s^2*(a^2+z^2))) := by
  let Λ := 4*A^2*K^2 / ν^3
  have hΛ : 0 < Λ := by unfold Λ; positivity
  have hΛ' : Λ * ν^3 = 4*A^2*K^2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨Λ*(12*K+390*K^3+32*ν^3) + 64*A^2*K^2,Λ,by positivity,hΛ,?_⟩
  intro s d E B y p q r t a z u v a' z' hd hr ht hu hv ha hz hf
  have h := band_curl_energy_coercive hν hK hA hd hr ht hu hv hf
  have hy : y^2 ≤ s^2*(d^2+E^2)+y^2 := le_add_of_nonneg_left (by positivity)
  linarith only [ha,hz,mul_le_mul_of_nonneg_left h hΛ.le,
    congrArg (fun c => c*(s^2*(a^2+z^2))) hΛ',
    mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 64*A^2*K^2)]

end RemovableSingularityLean.Weights
