/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVArea
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One differentiated column of the cutoff flux

§7. Multiplication by the flux radius bounds the derivative
of the normal, and thus the derivative of the full tensor along
the surface. The area factor occurs only in the flux.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry InnerProductSpace
open scoped RealInnerProductSpace

theorem band_curl_energy_column {s K : ℝ} (hs : 0 ≤ s) (hu : s ≤ 4) (hK : 0 < K)
    {e n Y h a a' : E3} (he : ‖e‖ = 1) (hh : s * ‖h‖ ≤ 4)
    {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} {D : (E3 × E3) →L[ℝ] E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hP : ‖P‖ ≤ K) (hD : ∀ p, ‖D p‖ ≤ K * ‖p‖)
    (hn : ⟪n,a⟫ = -⟪h,Y⟫)
    (ha : a' = svAreaFactor • ((toDual ℝ E3).symm (P a) + (toDual ℝ E3).symm (D (e,h) Y))) :
    s^2 * ⟪n,a⟫^2 ≤ 16 * ‖Y‖^2 ∧
    s^2 * ‖a'‖^2 ≤ svAreaFactor^2 * K^2 * (2*(s^2*‖a‖^2) + 32*‖Y‖^2) ∧
    ∃ r : ℝ, ⟪a',e⟫ = svAreaFactor * (P a e + r) ∧ (s*r)^2 ≤ 16*K^2*‖Y‖^2 := by
  constructor
  · have h₀ : s * |⟪h,Y⟫| ≤ 4 * ‖Y‖ := by
      refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h Y) hs).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg Y)
    rw [hn,neg_sq,← mul_pow,← sq_abs,abs_mul,abs_of_nonneg hs]
    exact (pow_le_pow_left₀ (by positivity) h₀ 2).trans_eq (by ring)
  let u := (toDual ℝ E3).symm (P a)
  let v := (toDual ℝ E3).symm (D (e,h) Y)
  have hv : s * ‖v‖ ≤ 4 * K * ‖Y‖ := by
    have hh' : s * ‖(e,h)‖ ≤ 4 := by
      rw [Prod.norm_def,mul_max_of_nonneg _ _ hs,he,mul_one]
      exact max_le hu hh
    unfold v
    rw [LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left
      ((D (e,h)).le_of_opNorm_le (hD (e,h)) Y) hs).trans ?_
    rw [← mul_assoc,mul_left_comm s,mul_comm 4 K]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hK.le) (norm_nonneg Y)
  constructor
  · have hu' : ‖u‖ ≤ K * ‖a‖ := by
      unfold u
      rw [LinearIsometryEquiv.norm_map]
      exact P.le_of_opNorm_le hP a
    have h₀ : s * ‖u + v‖ ≤ s * (K * ‖a‖) + 4 * K * ‖Y‖ := by
      refine (mul_le_mul_of_nonneg_left (norm_add_le u v) hs).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hu' hs) hv
    have h₁ : (s * ‖u + v‖)^2 ≤ K^2 * (2*(s^2*‖a‖^2) + 32*‖Y‖^2) := by
      linarith only [pow_le_pow_left₀ (by positivity) h₀ 2,sq_nonneg (s * (K * ‖a‖) - 4 * K * ‖Y‖)]
    rw [ha,norm_smul,Real.norm_of_nonneg svAreaFactor_pos.le]
    change s^2 * (svAreaFactor * ‖u + v‖)^2 ≤ _
    rw [mul_pow,mul_left_comm,← mul_pow, mul_assoc (svAreaFactor^2)]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  · refine ⟨⟪v,e⟫,?_,?_⟩
    · rw [ha,real_inner_smul_left,inner_add_left,toDual_symm_apply]
    have h₀ := abs_real_inner_le_norm v e
    rw [he,mul_one] at h₀
    rw [← sq_abs,abs_mul,abs_of_nonneg hs]
    exact (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left h₀ hs).trans hv) 2).trans_eq (by ring)

end RemovableSingularityLean.Weights
