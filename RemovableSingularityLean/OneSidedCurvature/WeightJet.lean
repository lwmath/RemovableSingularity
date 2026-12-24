/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.OneSidedCurvature.MassCutGradient
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tangential gradient of the weighted cutoff

§4. Differentiate the product before projecting onto the tangent
plane. This bounds the cutoff term by the ambient operator norm and
retains the tangential derivative of the height in the weight term.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3} {χ H : E3 → ℝ} {x : E3}

/-- Tangential product rule for ambient differentiable factors. -/
theorem weight_gradient_product {w : E3 → ℝ} (hs : embedded_surface S) (hx : x ∈ S)
    (hc : DifferentiableAt ℝ χ x) (hw : DifferentiableAt ℝ w x) :
    gapBaseGradient S (χ * w) x =
      χ x • gapBaseGradient S w x + w x • gapBaseGradient S χ x := by
  obtain ⟨g,hg⟩ := hs x hx
  have he : gradient (χ * w) x = χ x • gradient w x + w x • gradient χ x := by
    rw [gradient, gradient, gradient, fderiv_mul hc hw, map_add, map_smul, map_smul]
  rw [higher_gradient_local hs hx hg (hc.mul hw), higher_gradient_local hs hx hg hw,
    higher_gradient_local hs hx hg hc, he, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, add_smul, smul_sub, smul_sub, smul_smul, smul_smul]
  abel

/-- Tangential derivative of a real power at a positive value. -/
theorem weight_gradient_rpow {a : ℝ} (hs : embedded_surface S) (hx : x ∈ S)
    (hh : DifferentiableAt ℝ H x) (hH : 0 < H x) :
    gapBaseGradient S (fun y => H y ^ a) x =
      (a * H x ^ (a - 1)) • gapBaseGradient S H x := by
  obtain ⟨g,hg⟩ := hs x hx
  have hw := hh.hasFDerivAt.rpow_const (p := a) (Or.inl hH.ne')
  have he : gradient (fun y => H y ^ a) x = (a * H x ^ (a - 1)) • gradient H x := by
    rw [gradient, gradient, hw.fderiv, map_smul]
  rw [higher_gradient_local hs hx hg hw.differentiableAt, higher_gradient_local hs hx hg hh,
    he, real_inner_smul_right, smul_sub, smul_smul]

/-- Pointwise estimate for the weighted cutoff used with exponent s. -/
theorem weight_jet {p s L f : ℝ} (hs : embedded_surface S) (hx : x ∈ S)
    (hc : DifferentiableAt ℝ χ x) (hh : DifferentiableAt ℝ H x) (hH : 0 < H x)
    (hχ : χ x ∈ Icc (0 : ℝ) 1) (hl : ‖fderiv ℝ χ x‖ ≤ L)
    (hf : ‖gapBaseGradient S H x‖ ≤ 2 * f) (hp : 0 < p) (hsp : 0 < s) :
    ‖gapBaseGradient S (fun y => χ y * H y ^ (-p / s)) x‖ ≤
      H x ^ (-p / s) * (L + 2 * (p / s) * (f / H x)) := by
  have hw := hh.hasFDerivAt.rpow_const (p := -p / s) (Or.inl hH.ne')
  have hpos := Real.rpow_pos_of_pos hH (-p / s)
  change ‖gapBaseGradient S (χ * (fun y => H y ^ (-p / s))) x‖ ≤ _
  rw [weight_gradient_product hs hx hc hw.differentiableAt, weight_gradient_rpow hs hx hh hH,
    mul_add, add_comm (H x ^ (-p / s) * L)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hf (abs_nonneg _)).trans_eq ?_
    have ha : |-p / s| = p / s := by rw [neg_div, abs_neg, abs_of_pos (div_pos hp hsp)]
    rw [abs_mul, ha, Real.rpow_sub_one hH.ne', abs_of_pos (div_pos hpos hH)]
    ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left ((mass_cut_gradient hs hx hc).trans hl) hpos.le

end RemovableSingularityLean.OneSidedCurvature
