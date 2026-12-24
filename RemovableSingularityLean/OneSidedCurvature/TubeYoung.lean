/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform absorption of the weighted tilt and height terms

§4. After factoring out the fixed height weight, split at
a multiple of the reciprocal margin. The resulting constant is independent
of the exponent increment in the open unit interval.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

private theorem tube_young_height {f H η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hH : H ∈ Ioc (0 : ℝ) 1) (hf : f ∈ Icc (0 : ℝ) 1) :
    H ^ (-η) * (f ^ 2 + H ^ 2) ≤ (f / H) ^ η + 1 := by
  have hpow (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x ^ 2 ≤ x ^ η := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 hη.1.le (hη.2.le.trans (by norm_num))
  have hi := Real.rpow_pos_of_pos hH.1 η
  have hnn := (inv_pos.mpr hi).le
  rw [mul_add, Real.rpow_neg hH.1.le, Real.div_rpow hf.1 hH.1.le, div_eq_mul_inv,
    mul_comm (f ^ η)]
  apply add_le_add (mul_le_mul_of_nonneg_left (hpow f hf) hnn)
  exact (mul_le_mul_of_nonneg_left (hpow H ⟨hH.1.le, hH.2⟩) hnn).trans_eq
    (inv_mul_cancel₀ hi.ne')

theorem tube_young_margin {A θ c r η z : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hc : 1 ≤ c) (hscale : A ≤ θ * c ^ 2) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hz : 0 ≤ z) :
    A / r ^ 2 * (z ^ η + 1) ≤ θ * z ^ (2 + η) + A * (c + 1) / r ^ 3 := by
  have hr' := hr.1
  have hc' := zero_lt_one.trans_le hc
  have hbase : A / r ^ 2 * (c / r + 1) ≤ A * (c + 1) / r ^ 3 := by
    calc
      _ = A * (c + r) / r ^ 3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr.2) hA.le) (by positivity)
  rcases le_total z (c / r) with h | h
  · have hc₁ : 1 ≤ c / r := (one_le_div hr').mpr (hr.2.trans hc)
    have hsmall : z ^ η ≤ c / r := (Real.rpow_le_rpow hz h hη.1.le).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hc₁ hη.2.le)
    exact (mul_le_mul_of_nonneg_left (add_le_add hsmall le_rfl)
      (by positivity : 0 ≤ A / r ^ 2)).trans (hbase.trans (le_add_of_nonneg_left (by positivity)))
  · have hb : A / r ^ 2 ≤ θ * z ^ 2 := by
      calc
        _ ≤ θ * c ^ 2 / r ^ 2 := div_le_div_of_nonneg_right hscale (by positivity)
        _ = θ * (c / r) ^ 2 := by rw [div_pow, mul_div_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hθ.le
    rw [mul_add, mul_one, Real.rpow_add ((div_pos hc' hr').trans_le h), Real.rpow_two,
      ← mul_assoc θ]
    apply add_le_add (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hz _))
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ A / r ^ 2)
      (le_add_of_nonneg_left (by positivity : 0 ≤ c / r))).trans hbase

/-- Absorb the lower powers at the cost of the inverse cube of the margin. -/
theorem tube_young {p : ℝ} (hp : 0 < p) :
    ∀ {A θ : ℝ}, 0 < A → 0 < θ → ∃ B : ℝ, 0 < B ∧ ∀ {r η H f : ℝ},
      r ∈ Ioc (0 : ℝ) 1 → η ∈ Ioo (0 : ℝ) 1 → H ∈ Ioc (0 : ℝ) 1 → f ∈ Icc (0 : ℝ) 1 →
      A / r ^ 2 * (H ^ (-(p + η)) * (f ^ 2 + H ^ 2)) ≤
        θ * (H ^ (-p) * (f / H) ^ (2 + η)) + B / r ^ 3 * H ^ (-p) := by
  intro A θ hA hθ
  let c := A / θ + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (div_nonneg hA.le hθ.le)
  have hscale : A ≤ θ * c ^ 2 := by
    apply (div_le_iff₀' hθ).mp
    rw [sq]
    exact (le_add_of_nonneg_right zero_le_one : A / θ ≤ c).trans
      (le_mul_of_one_le_right (zero_le_one.trans hc) hc)
  refine ⟨A * (c + 1), by positivity, ?_⟩
  intro r η H f hr hη hH hf
  have hP : 0 ≤ H ^ (-p) := zero_le_one.trans
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hH.1 hH.2 (neg_nonpos.mpr hp.le))
  have hsplit : H ^ (-(p + η)) = H ^ (-p) * H ^ (-η) := by
    rw [← Real.rpow_add hH.1, neg_add]
  calc
    _ = H ^ (-p) * (A / r ^ 2 * (H ^ (-η) * (f ^ 2 + H ^ 2))) := by rw [hsplit]; ring
    _ ≤ H ^ (-p) * (A / r ^ 2 * ((f / H) ^ η + 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (tube_young_height hη hH hf) (by positivity)) hP
    _ ≤ H ^ (-p) * (θ * (f / H) ^ (2 + η) + A * (c + 1) / r ^ 3) :=
      mul_le_mul_of_nonneg_left
        (tube_young_margin hA hθ hc hscale hr hη (div_nonneg hf.1 hH.1.le)) hP
    _ = _ := by ring

end RemovableSingularityLean.OneSidedCurvature
