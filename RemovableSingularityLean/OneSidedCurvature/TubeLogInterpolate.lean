/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interpolating the principal logarithmic terms

§4. Use a small fraction of the full trace estimate.
The remaining fraction needs only the upper bound on the radial
contraction. This keeps a positive multiple of the defect squared.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_log_interpolate {a c Z X δ D f s q γ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hs : 0 < s) (hq : q ∈ Icc 0 s) (hf : a * f ^ 2 ≤ s)
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hz : c * D ^ 2 - δ ≤ Z) (hx : 2 * X ≤ Z * q + δ * f ^ 2) :
    γ * c * D ^ 2 / s - (1 + 1 / a) * δ / s ≤ Z / s - (2 - 2 * γ) * X / s ^ 2 := by
  let w := s - (1 - γ) * q
  have hw : w ≤ s := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hγ.2) hq.1)
  have hw' : γ * s ≤ w := by
    unfold w
    linarith only [mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr hγ.2)]
  have hw₀ := (mul_nonneg hγ.1 hs.le).trans hw'
  have he : γ * s * (c * D ^ 2) - s * δ ≤ w * Z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz hw₀)
    rw [mul_sub]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hw' (by positivity))
      (mul_le_mul_of_nonneg_right hw hδ)
  have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hγ.2)
  have h₂ : (1 - γ) * (δ * f ^ 2) ≤ 1 / a * δ * s := by
    refine (mul_le_of_le_one_left (by positivity) (sub_le_self _ hγ.1)).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hf hδ]
  have h₃ : γ * c * D ^ 2 * s - (1 + 1 / a) * δ * s ≤ Z * s - (2 - 2 * γ) * X := by
    unfold w at he
    linarith only [he,h₁,h₂]
  rw [← sub_div]
  calc
    _ = (γ * c * D ^ 2 * s - (1 + 1 / a) * δ * s) / s ^ 2 := by field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right h₃ (sq_nonneg _)).trans_eq (by field_simp)

end RemovableSingularityLean.OneSidedCurvature
