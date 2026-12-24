/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute bounds for the signed integrals

§7. For integrability alone, use the
full radius defect and bound the incoming term on both sides.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped RealInnerProductSpace

theorem band_moment_annulus_bounds {G H p Z : E3} {b l K s : ℝ} (f : ℝ)
    (hl : 0 < l) (hb : |b| ≤ 1) (hg : l*‖G‖^2 ≤ ⟪H,G⟫)
    (hp : ‖p‖ ≤ K/s) :
    let D := 2*(f^2*‖H-p‖^2) + 2*K^2*(f/s)^2
    |f^2*⟪b • H,b • G⟫| ≤ (1/l)*D ∧
    |f^2*⟪b • H,Z⟫| ≤ D + f^2*‖Z‖^2 := by
  intro D
  have hh : f^2 * ‖H‖^2 ≤ D := by
    have hu : ‖H‖ ≤ ‖H-p‖ + K/s :=
      (norm_le_norm_sub_add H p).trans (add_le_add_right hp _)
    have h := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h' : ‖H‖^2 ≤ 2*‖H-p‖^2 + 2*(K/s)^2 := by
      linarith only [h,sq_nonneg (‖H-p‖ - K/s)]
    refine (mul_le_mul_of_nonneg_left h' (sq_nonneg f)).trans_eq ?_
    unfold D
    rw [div_pow,div_pow]
    ring
  have hnorm (v : E3) : ‖b • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  have he (v : E3) : |f^2*⟪b • H,v⟫| ≤ f^2*(‖H‖*‖v‖) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg f)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hnorm H) (norm_nonneg _))) (sq_nonneg f)
  constructor
  · have hG : ‖G‖ ≤ 1/l * ‖H‖ := by
      by_cases h : G = 0
      · rw [h,norm_zero]; positivity
      have h' := hg.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
      rw [sq,← mul_assoc] at h'
      rw [one_div,← div_eq_inv_mul,le_div_iff₀' hl]
      exact le_of_mul_le_mul_right h' (norm_pos_iff.mpr h)
    refine (he _).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((hnorm G).trans hG) (norm_nonneg H)) (sq_nonneg f)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/l))
    ring
  refine (he Z).trans ?_
  have h : ‖H‖ * ‖Z‖ ≤ ‖H‖^2 + ‖Z‖^2 := by
    linarith only [sq_nonneg (‖H‖ - ‖Z‖),mul_nonneg (norm_nonneg H) (norm_nonneg Z)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg f)).trans
    ((mul_add _ _ _).le.trans (add_le_add_left hh _))

theorem band_moment_annulus_remainder {S : Set E3} {x e : E3} {c : E3 → ℝ}
    {a b η K : ℝ} (w ψ s θ : ℝ) (hs : embedded_surface S) (hx : x ∈ S)
    (hx' : x ≠ 0) (hb : 0 ≤ b) (hb' : b ≤ η) (he : ‖e‖ = 1) (ha : 0 ≤ a) (ha' : a ≤ K) :
    let Q := c x^2 * w
    let f := c x * √(w * ψ)
    let r := 2*c x*w*⟪gapBaseGradient S c x,e⟫ + θ*Q*⟪‖x‖⁻¹ • bandR S x,e⟫
    let L := (K * (2*√(w * ψ)*‖gapBaseGradient S c x‖))^2 + (K * (|θ*f| * ‖x‖⁻¹))^2
    f ≠ 0 → |r * ψ * b * a / s| ≤ 3*η^2*(f/s)^2 + 1/4*L := by
  intro Q f r L hf
  have hh (v : E3) (hv : ‖v‖ = 1) :=
    band_moment_signed_remainder (χ := c) (a := a) (e := v) (K := K) w ψ s θ 0 0
      hs hx hx' one_pos hb hb' univ hf (fun _ => ⟨hv,ha,ha'⟩)
  have h := hh e he
  have h' := hh (-e) ((norm_neg _).trans he)
  simp only [indicator_of_mem (mem_univ x),abs_zero,zero_mul,mul_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero,mul_one,inner_neg_right,
    mul_neg,← neg_add,neg_mul,neg_div] at h h'
  exact abs_le.mpr ⟨neg_le.mp h',h⟩

end RemovableSingularityLean.Weights
