/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentPotential
public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusRadius
import RemovableSingularityLean.OneSidedCurvature.MassRadiusInter
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scaled potential in the two tests

§7. Use the same lower bound in the exchange
and discontinuous tests. The weighted square of the potential
is controlled by the ordinary energy on the rescaled window.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric LocalGeometry OneSidedCurvature RemovalCriteria

theorem band_moment_potential_scale {S : Set E3} {R C s B : ℝ} {y : E3}
    (hs : embedded_surface S) (hR : R ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C)
    (hs₀ : 0 ≤ s) (hB : 0 ≤ B) :
    let V := {z : E3 | R • z ∈ S} ∩ {z | 1/64 < ‖z‖ ∧ ‖z‖ < 1/4}
    let x := R • y
    y ∈ V → s ≤ B*(‖x‖/R)*relativeCurvatureRadius S x →
    ∀ q m : ℝ, -C ≤ q → q ≤ C*(1+gapBaseCurvature S x^2) → m ∈ Icc (0:ℝ) 1 →
    let Q := m*(R^2*q);
    -C ≤ R^2*q ∧ -C ≤ Q ∧
      |Q| ≤ C*(1+gapBaseCurvature V y^2) ∧
      s^2*Q^2 ≤ (2*B^2*C)*C*(1+gapBaseCurvature V y^2) := by
  intro V x hy hb q m hq hq' hm Q
  have hr := hR.1
  have hx : 0 < ‖x‖ := by
    unfold x
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_pos hr (lt_trans (by norm_num) hy.2.1)
  have he : gapBaseCurvature V y = R * gapBaseCurvature S x := by
    have hc : embedded_surface ((fun z : E3 => R • z) ⁻¹' S) := by
      simpa only [zero_add] using embedded_surface_dilation (p := 0) hr hs
    have ho : IsOpen {z : E3 | 1/64 < ‖z‖ ∧ ‖z‖ < 1/4} :=
      (isOpen_lt (continuous_const (y := (1/64 : ℝ))) (show Continuous fun z : E3 => ‖z‖ from continuous_norm)).inter
        (isOpen_lt continuous_norm (continuous_const (y := (1/4 : ℝ))))
    have hy' : (0:E3) + R • y ∈ S := by rw [zero_add]; exact hy.1
    refine (mass_curvature_inter hc ho hy).trans ?_
    simpa only [zero_add] using gapBaseCurvature_dilation (p := 0) hr hs hy'
  have hu := pow_le_one₀ hr.le hR.2 (n := 2)
  have h₀ : -C ≤ R^2*q := by
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg R),mul_le_mul_of_nonneg_right hu hC]
  have h₁ : -C ≤ Q := by
    unfold Q
    linarith only [mul_le_mul_of_nonneg_left h₀ hm.1,mul_le_mul_of_nonneg_right hm.2 hC]
  have h₂ : |Q| ≤ C*(1+gapBaseCurvature V y^2) := by
    rw [he,mul_pow]
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [h₁,mul_nonneg hC (mul_nonneg (sq_nonneg R) (sq_nonneg (gapBaseCurvature S x)))]
    have h₃ : R^2*q ≤ C*(1+R^2*gapBaseCurvature S x^2) := by
      linarith only [mul_le_mul_of_nonneg_left hq' (sq_nonneg R),mul_le_mul_of_nonneg_right hu hC]
    exact (mul_le_mul_of_nonneg_left h₃ hm.1).trans (mul_le_of_le_one_left (by positivity) hm.2)
  have hk := gapBaseCurvature_nonneg S x
  have hc : s*R*(1+gapBaseCurvature S x) ≤ B := by
    unfold relativeCurvatureRadius at hb
    have h := (le_div_iff₀ (by positivity)).mp
      (cappedRadius_le_reciprocal (S := S) (x := x) hy.1 (‖x‖/100))
    have h' : s * R ≤ B * cappedRadius S (‖x‖/100) x := by
      exact (mul_le_mul_of_nonneg_right hb hr.le).trans_eq (by field_simp)
    exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans (by
      rw [mul_assoc]; exact mul_le_of_le_one_right hB h)
  have h₄ : |Q| ≤ m*(R^2*(C*(1+gapBaseCurvature S x^2))) := by
    unfold Q
    rw [abs_mul,abs_of_nonneg hm.1,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith only [hq,mul_nonneg hC (sq_nonneg (gapBaseCurvature S x))],hq'⟩)
        (sq_nonneg _)) hm.1
  have h₅ : s^2*|Q| ≤ 2*B^2*C := by
    have h₆ := h₄.trans (mul_le_of_le_one_left (by positivity) hm.2)
    have h₇ := pow_le_pow_left₀ (by positivity) hc 2
    have h₈ := mul_le_mul_of_nonneg_right h₇ hC
    linarith only [mul_le_mul_of_nonneg_left h₆ (sq_nonneg s),h₈,
      show 0 ≤ B^2*C by positivity,
      show 0 ≤ s^2*R^2*gapBaseCurvature S x*C by positivity]
  refine ⟨h₀,h₁,h₂,?_⟩
  rw [← sq_abs Q,sq |Q|,← mul_assoc,mul_assoc (2*B^2*C) C]
  exact mul_le_mul h₅ h₂ (abs_nonneg _) (by positivity)

end RemovableSingularityLean.Weights
