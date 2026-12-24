/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CollarSeam
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lifting a tangent vector across the collar seam

§3. The lift takes values in the plane given by
⟪N, w⟫ = σ a. It agrees with the graph lift off the cutoff and with
the product splitting where the slope parameter σ vanishes.
-/

public section

open NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {N v : E3} {k σ : ℝ}

/-- The lift of a foot vector with projected gradient `N`, cutoff `k`
and slope parameter `σ`. The two coefficients have a common denominator. -/
@[expose] noncomputable def collarLift (N v : E3) (k σ : ℝ) : E3 × ℝ :=
  let H := σ + k * ‖N‖
  let d := σ * H + k * ‖N‖ ^ 2
  (v - (k * ⟪N, v⟫ / d) • N, H * ⟪N, v⟫ / d)

private theorem collarLift_positive (hk : 0 ≤ k) (hσ : 0 ≤ σ)
    (h : 0 < σ ∨ (0 < k ∧ N ≠ 0)) :
    0 < σ + k * ‖N‖ ∧ 0 < σ * (σ + k * ‖N‖) + k * ‖N‖ ^ 2 := by
  rcases h with hp | ⟨hp, hN⟩
  · have hH := add_pos_of_pos_of_nonneg hp (mul_nonneg hk (norm_nonneg N))
    exact ⟨hH, add_pos_of_pos_of_nonneg (mul_pos hp hH) (mul_nonneg hk (sq_nonneg _))⟩
  · have hn := norm_pos_iff.mpr hN
    have hH := add_pos_of_nonneg_of_pos hσ (mul_pos hp hn)
    exact ⟨hH, add_pos_of_nonneg_of_pos (mul_nonneg hσ hH.le) (mul_pos hp (sq_pos_of_pos hn))⟩

theorem collarLift_continuousAt (v : E3) (hk : 0 ≤ k) (hσ : 0 ≤ σ)
    (h : 0 < σ ∨ (0 < k ∧ N ≠ 0)) :
    ContinuousAt (fun z : E3 × E3 × ℝ × ℝ => collarLift z.1 z.2.1 z.2.2.1 z.2.2.2)
      (N, v, k, σ) := by
  have hd := (collarLift_positive hk hσ h).2.ne'
  unfold collarLift
  fun_prop (disch := exact hd)

/-- The lifted vector satisfies the tangent equation of the collar. -/
theorem collarLift_inner (v : E3) (hk : 0 ≤ k) (hσ : 0 ≤ σ)
    (h : 0 < σ ∨ (0 < k ∧ N ≠ 0)) :
    ⟪N, (collarLift N v k σ).1⟫ = σ * (collarLift N v k σ).2 := by
  have hd := (collarLift_positive hk hσ h).2.ne'
  simp only [collarLift, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The lift preserves the zero set, including at the seam. -/
theorem collarLift_eq_zero (v : E3) (hk : 0 ≤ k) (hσ : 0 ≤ σ)
    (h : 0 < σ ∨ (0 < k ∧ N ≠ 0)) :
    collarLift N v k σ = 0 ↔ v = 0 := by
  obtain ⟨hH, hd⟩ := collarLift_positive hk hσ h
  constructor
  · intro he
    have h₂ := congrArg Prod.snd he
    change (σ + k * ‖N‖) * ⟪N, v⟫ / (σ * (σ + k * ‖N‖) + k * ‖N‖ ^ 2) = 0 at h₂
    have hi := (mul_eq_zero.mp ((div_eq_zero_iff.mp h₂).resolve_right hd.ne')).resolve_left hH.ne'
    have h₁ := congrArg Prod.fst he
    simp only [collarLift, hi, mul_zero, zero_div, zero_smul, sub_zero] at h₁
    exact h₁
  · rintro rfl
    simp [collarLift]

/-- At the seam the signed speed is taken along the unit conormal. -/
theorem collarLift_split (v : E3) (hk : 0 < k) (hN : N ≠ 0) :
    collarLift N v k 0 = collarSplit (normalize N) v := by
  have hn := norm_ne_zero_iff.mpr hN
  simp only [collarLift, zero_mul, zero_add, collarSplit, NormedSpace.normalize,
    real_inner_smul_left, smul_smul]
  have h₁ : k * ⟪N, v⟫ / (k * ‖N‖ ^ 2) = ‖N‖⁻¹ * ⟪N, v⟫ * ‖N‖⁻¹ := by
    field_simp
  have h₂ : k * ‖N‖ * ⟪N, v⟫ / (k * ‖N‖ ^ 2) = ‖N‖⁻¹ * ⟪N, v⟫ := by
    field_simp
  rw [h₁, h₂]

/-- Where the cutoff vanishes, the horizontal component is unchanged. -/
theorem collarLift_base (N v : E3) (hσ : 0 < σ) :
    collarLift N v 0 σ = (v, ⟪N, v⟫ / σ) := by
  simp only [collarLift, zero_mul, add_zero, zero_div, zero_smul, sub_zero,
    mul_div_mul_left _ _ hσ.ne']

/-- The horizontal component lies in the same tangent plane as the
projected gradient and the foot vector. -/
theorem collarLift_tangent {f : E3 →L[ℝ] ℝ} (hN : f N = 0) (hv : f v = 0) (k σ : ℝ) :
    f (collarLift N v k σ).1 = 0 := by
  simp only [collarLift, map_sub, map_smul, hN, hv, smul_zero, sub_zero]

end RemovableSingularityLean.FiniteGenus
