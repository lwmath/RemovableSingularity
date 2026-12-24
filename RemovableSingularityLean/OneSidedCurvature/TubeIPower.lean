/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeYoung
public import RemovableSingularityLean.OneSidedCurvature.TubeWeightPower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comparing the logarithmic energy with the direct margin densities

§4. Charge the tilt and curvature terms at the fixed
coefficient. The loss of one inverse margin power occurs only in
the lower order term, after choosing the small coefficient of I.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

private theorem tube_i_cost {C K L : ℝ} (hC : 0 < C) (hK : 0 < K)
    {p η f H m χ v d r : ℝ} (hf : 0 ≤ f) (hH : 0 < H) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hχ : χ ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc 0 (L / r))
    (hm₁ : m ≤ K * H ^ (-(p + η))) (hm₂ : m ≤ K * H ^ (-p) * (1 + (f / H) ^ η)) :
    C * m * (χ ^ 2 * (1 + d ^ 2 + (f ^ 2 / H) ^ 2) + v ^ 2) ≤
      C * K * (H ^ (-(p + η)) * d ^ 2 + H ^ (-(p + η) - 2) * f ^ 4) +
      C * K * (1 + L ^ 2) / r ^ 2 * ((f / H) ^ η + 1) * H ^ (-p) := by
  have hr' := hr.1
  have h₁ : χ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hχ.1 hχ.2 2
  have h₂ : χ ^ 2 + v ^ 2 ≤ (1 + L ^ 2) / r ^ 2 := by
    rw [add_div,← div_pow]
    exact add_le_add (h₁.trans ((one_le_div (by positivity)).mpr
      (by simpa using pow_le_pow_left₀ hr'.le hr.2 2))) (pow_le_pow_left₀ hv.1 hv.2 2)
  have he : H ^ (-(p + η) - 2) = H ^ (-(p + η)) / H ^ 2 := by
    rw [Real.rpow_sub hH,Real.rpow_two]
  have h₃ := mul_le_mul hm₁ (mul_le_of_le_one_left
    (by positivity : 0 ≤ d ^ 2 + (f ^ 2 / H) ^ 2) h₁) (by positivity) (by positivity)
  have h₄ := mul_le_mul hm₂ h₂ (by positivity) (by positivity)
  rw [he]
  refine le_trans (b := C * (m * (χ ^ 2 * (d ^ 2 + (f ^ 2 / H) ^ 2)) +
      m * (χ ^ 2 + v ^ 2))) (le_of_eq (by ring)) ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hC.le).trans_eq (by ring)

theorem tube_i_power {l K L c C : ℝ} (hl : 0 < l) (hK : 0 < K)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧ ∀ {θ : ℝ}, 0 < θ → ∃ A : ℝ, 0 < A ∧
    ∀ {p η f H s χ v d t r J : ℝ},
      η ∈ Ioo (0 : ℝ) 1 → f ∈ Icc (0 : ℝ) 1 → H ∈ Ioc (0 : ℝ) 1 →
      l * f ^ 2 + H ^ 2 ≤ s → s ≤ K * f ^ 2 + H ^ 2 →
      r ∈ Ioc (0 : ℝ) 1 → χ ∈ Icc (0 : ℝ) 1 → v ∈ Icc 0 (L / r) →
      let m := H ^ (-(p + η)) * s ^ (η / 2)
      let I := H ^ (-p) * (f / H) ^ (2 + η)
      let Q := H ^ (-(p + η)) * d ^ 2
      let T := H ^ (-(p + η) - 2) * f ^ 4
      χ ^ 2 * m * (l / 4 * t ^ 2 + c * (f / H) ^ 2) -
        C * m * (χ ^ 2 * (1 + d ^ 2 + (f ^ 2 / H) ^ 2) + v ^ 2) ≤ J →
      χ ^ 2 * I - (B * (Q + T) + θ * I + A / r ^ 3 * H ^ (-p)) ≤ a * J := by
  obtain ⟨k,R,hk,hR,hpow⟩ := tube_weight_power hl hK
  let a := (c * k)⁻¹
  let B := a * (C * R)
  let D := B * (1 + L ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨B,a,hB,ha,?_⟩
  intro θ hθ
  let z := D / θ + 1
  have hz : 1 ≤ z := le_add_of_nonneg_left (by positivity)
  have hscale : D ≤ θ * z ^ 2 := by
    apply (div_le_iff₀' hθ).mp
    rw [sq]
    exact (le_add_of_nonneg_right zero_le_one : D / θ ≤ z).trans
      (le_mul_of_one_le_right (zero_le_one.trans hz) hz)
  have hz' := zero_lt_one.trans_le hz
  refine ⟨D * (z + 1),by positivity,?_⟩
  intro p η f H s χ v d t r J hη hf hH hlo hhi hr hχ hv m I Q T hj
  have hf' := hf.1
  have hH' := hH.1
  have hm : 0 ≤ m := mul_nonneg (Real.rpow_nonneg hH'.le _)
    (Real.rpow_nonneg (le_trans (by positivity) hlo) _)
  obtain ⟨h₁,h₂,h₃⟩ := hpow (p := p) hη hf hH hlo hhi
  have hcost := tube_i_cost (d := d) hC hR hf' hH' hr hχ hv h₂ h₃
  have hmain : χ ^ 2 * I ≤ a * (χ ^ 2 * m * (l / 4 * t ^ 2 + c * (f / H) ^ 2)) := by
    unfold a
    apply (le_inv_mul_iff₀ (by positivity)).mpr
    calc
      _ = χ ^ 2 * c * (k * I) := by ring
      _ ≤ χ ^ 2 * c * (m * (f / H) ^ 2) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ χ ^ 2 * m * l * t ^ 2 by positivity]
  have hy := mul_le_mul_of_nonneg_right
    (tube_young_margin hD hθ hz hscale hr hη (div_nonneg hf' hH'.le))
    (Real.rpow_nonneg hH'.le (-p))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj ha.le)
  rw [mul_sub]
  refine sub_le_sub hmain ((mul_le_mul_of_nonneg_left hcost ha.le).trans ?_)
  unfold Q T I
  unfold D B at hy ⊢
  simp only [div_eq_mul_inv] at hy ⊢
  linarith only [hy]


end RemovableSingularityLean.OneSidedCurvature
