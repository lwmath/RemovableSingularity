/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity of the radial pairing

§7. Keep an explicit error budget in the
contraction, using its strict margin to absorb the cross term.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Weights Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α c ζ r : ℝ} {Γ X : E} {N : ℕ}

theorem radial_pairing_lower {a e b θ : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (ht : 0 < θ) (hb : 0 < b) (hx : b ≤ ‖X‖)
    (hc : ‖Γ - θ • X‖ ≤ a * ‖Γ‖ + e)
    (he : e ^ 2 ≤ (1-a) * (θ ^ 2 * b ^ 2 / 2)) :
    b ^ 2 / 4 * θ ≤ ⟪Γ,X⟫ := by
  have hm := sub_pos.mpr ha'
  have hu : (a * ‖Γ‖ + e) ^ 2 ≤ a * ‖Γ‖ ^ 2 + θ ^ 2 * b ^ 2 / 2 := by
    apply le_of_mul_le_mul_left _ hm
    nlinarith only [he,mul_nonneg ha (sq_nonneg ((1-a)*‖Γ‖ - e))]
  have hh := (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans hu
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le] at hh
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hx 2) (sq_nonneg θ)
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [hh,hl,mul_nonneg hm.le (sq_nonneg ‖Γ‖)]

theorem radial_field_bound {a e θ : ℝ} (ha : a < 1) (ht : 0 ≤ θ)
    (hc : ‖Γ - θ • X‖ ≤ a * ‖Γ‖ + e) :
    ‖Γ‖ ≤ (θ * ‖X‖ + e) / (1-a) := by
  have h := norm_le_norm_sub_add Γ (θ • X)
  rw [norm_smul,Real.norm_of_nonneg ht] at h
  apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
  linarith only [h,hc]

end RemovableSingularityLean.StableRemoval
