/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCorrection
public import RemovableSingularityLean.IntrinsicFlux.FluxPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular ratio without a normalized direction at critical points

§7. Use the same transverse entry and
rotation derivative as in the intrinsic argument.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open OneSidedCurvature RemovalCriteria IntrinsicFlux Real

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

theorem radial_ratio_frame {P : Mat} {l L : ℝ} (hl : 0 < l)
    (hp : P.IsSymm) (he : frameElliptic l L P) (γ : ℝ) :
    let ρ := √P.det
    let q := γ^2 * P 1 1 / ρ
    l/L * γ^2 ≤ q ∧ q ≤ L/l * γ^2 ∧
    γ^2/2 * log (q / γ^2) = γ^2 * fluxLogRatio P 0 ∧
    HasDerivAt (fluxLogRatio P) (-(P 0 1)/P 1 1) 0 ∧
    ∀ i, P i 0 - (P 0 1 / P 1 1) * P i 1 = if i = 0 then P.det / P 1 1 else 0 := by
  intro ρ q
  obtain ⟨hr,hd,hd',h₁,h₂,_,hf⟩ := flux_phase_derivatives hl hp he 0
  have heq : fluxRotD P 0 = P 1 1 := by simp [fluxRotD,frameQuadratic]
  rw [heq] at hd hd' h₁ h₂ hf
  have hv := hl.trans_le hd
  have hL := hv.trans_le hd'
  have hρ : l ≤ ρ := by
    have H := (mul_le_mul hd h₁ hl.le hv.le)
    rw [mul_div_cancel₀ _ hv.ne'] at H
    exact le_sqrt_of_sq_le (by simpa only [sq] using H)
  have hρ' : ρ ≤ L := by
    have H := mul_le_mul hd' h₂ (hl.le.trans h₁) hL.le
    rw [mul_div_cancel₀ _ hv.ne'] at H
    exact sqrt_le_iff.mpr ⟨hL.le,by simpa only [sq] using H⟩
  have hq : q = P 1 1 / ρ * γ^2 := by unfold q;ring
  refine ⟨?_,?_,?_,?_,flux_frame_radial hp hv⟩
  · rw [hq]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ hv.le hd hr hρ') (sq_nonneg _)
  · rw [hq]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ hL.le hd' hl hρ) (sq_nonneg _)
  · by_cases hz : γ = 0
    · simp [hz]
    rw [hq,mul_div_cancel_right₀ _ (pow_ne_zero 2 hz),fluxLogRatio,heq,
      log_div hv.ne' hr.ne',log_div (sqrt_pos_of_pos hv).ne' (sqrt_pos_of_pos hr).ne',
      log_sqrt hv.le,log_sqrt hr.le]
    ring
  simpa only [fluxRotB,sin_zero,cos_zero,mul_zero,zero_mul,one_pow,
    zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one,zero_add] using hf

end RemovableSingularityLean.StableRemoval
