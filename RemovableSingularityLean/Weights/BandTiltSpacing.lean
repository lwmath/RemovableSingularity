/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTGap
public import RemovableSingularityLean.OneSidedCurvature.TubeSheetPair
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative spacing along the tilted normal

§6. Work in units of the common graph disk. Subtract
the two graph equations at the first normal foot before moving the
gap back to the vertical line. This retains the size of the gap even
when both heights are much larger than their difference.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature Metric Set
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
variable {u v : Plane → ℝ} {w y : Plane} {τ σ a b ε C : ℝ}

private theorem tilt_absorb {z t q : ℝ} (hz : 0 < z) (hq : 0 ≤ q) (hq' : q ≤ 1/8)
    (h : |t-z| ≤ q * |t| + q * z) : 0 < t ∧ |t-z| ≤ 4*q*z := by
  have hh : |t| ≤ |t-z| + z := by
    simpa only [Real.norm_eq_abs,abs_of_pos hz] using norm_le_norm_sub_add t z
  have hb : |t-z| ≤ 4*q*z := by
    linarith only [h,mul_le_mul_of_nonneg_left hh hq,
      mul_le_mul_of_nonneg_right hq' (abs_nonneg (t-z)),mul_nonneg hq hz.le]
  exact ⟨by linarith only [(abs_le.mp hb).1,mul_le_mul_of_nonneg_right hq' hz.le,hz],hb⟩

theorem band_tilt_spacing {p γ : ℝ}
    (hu : ∀ x ∈ ball 0 1, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ ball 0 1, ContDiffAt ℝ 2 v x)
    (ho : ∀ x ∈ ball 0 1, u x < v x) (hC : 0 < C)
    (hg : dtNormBound (v-u) (1/2) p γ (C * (v-u) 0))
    (hl : (v-u) 0 ≤ C * (v-u) y)
    (hy : y ∈ ball 0 (1/4)) (hw : ‖w‖ ≤ ε)
    (hb : 0 < b) (hunit : ‖w‖ ^ 2 + b ^ 2 = 1)
    (hτ : |τ| ≤ ε) (hσ : |σ| ≤ ε)
    (hs : ∀ x ∈ closedBall y (ε^2), ‖D v x‖ ≤ ε)
    (h₁ : a + τ*b = u (y + τ • w)) (h₂ : a + σ*b = v (y + σ • w))
    (hsmall : (2+C^2)*ε^2 ≤ 1/8) :
    τ < σ ∧ |(σ-τ) - (v y-u y)| ≤ 4*((2+C^2)*ε^2)*(v y-u y) := by
  have hw' := (norm_nonneg w).trans hw
  have hd (t : ℝ) (ht : |t| ≤ ε) : y + t • w ∈ closedBall y (ε^2) := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,sq]
    exact mul_le_mul ht hw (norm_nonneg w) hw'
  have hsub : closedBall y (ε^2) ⊆ ball 0 (1/2) := by
    intro x hx
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hx
    linarith only [dist_triangle x y 0,hx,hy,hsmall,mul_nonneg (sq_nonneg C) (sq_nonneg ε)]
  have he : ball (0:Plane) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hy' := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2) hy
  have hz := sub_pos.mpr (ho y (he hy'))
  have hdiff := (convex_closedBall y (ε^2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := v) (fun x hx => (hv x (he (hsub hx))).differentiableAt (by decide)) hs
    (hd τ hτ) (hd σ hσ)
  rw [Real.norm_eq_abs,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs] at hdiff
  have ht := (convex_ball (0:Plane) (1/2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := v-u) (fun x hx => ((hv x (he hx)).sub (hu x (he hx))).differentiableAt (by decide))
    (fun x hx => (hg.1 x hx).2) hy' (hsub (hd τ hτ))
  have h₀ : 0 < (v-u) 0 := sub_pos.mpr (ho 0 (mem_ball_self zero_lt_one))
  have hgap := ht.trans ((mul_le_mul_of_nonneg_left
    (show ‖y + τ • w - y‖ ≤ ε^2 by rw [← dist_eq_norm]; exact hd τ hτ)
    (mul_nonneg hC.le h₀.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hC.le) (sq_nonneg ε)))
  simp only [Real.norm_eq_abs,Pi.sub_apply] at hgap
  have hb' : |1-b| ≤ ε^2 := by
    have hb₁ : b ≤ 1 := by nlinarith only [hunit,sq_nonneg ‖w‖]
    rw [abs_of_nonneg (sub_nonneg.mpr hb₁)]
    nlinarith only [hunit,pow_le_pow_left₀ (norm_nonneg w) hw 2,
      mul_nonneg hb.le (sub_nonneg.mpr hb₁)]
  have h₃ := mul_le_mul_of_nonneg_left hb' (abs_nonneg (σ-τ))
  rw [← abs_mul] at h₃
  have h₄ := hdiff.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (abs_nonneg (σ-τ))) hw')
  have hh := tilt_absorb (t := σ-τ) hz (by positivity) hsmall (by
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,(abs_le.mp h₃).1,(abs_le.mp h₃).2,
      (abs_le.mp h₄).1,(abs_le.mp h₄).2,(abs_le.mp hgap).1,(abs_le.mp hgap).2,
      mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg ε)) (abs_nonneg (σ-τ)),
      mul_nonneg (sq_nonneg ε) hz.le])
  exact ⟨sub_pos.mp hh.1,hh.2⟩

end RemovableSingularityLean.Weights
