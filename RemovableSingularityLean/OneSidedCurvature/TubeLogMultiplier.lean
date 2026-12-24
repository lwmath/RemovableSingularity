/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Error in the gradient of one logarithmic multiplier

§4. Multiply the quotient derivative by s before
estimating it. Only one inverse power of s remains, compensated by
two factors of the regularized length.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_multiplier {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s b u d : ℝ} {Y T Z X W : E3},
      0 < s → 0 ≤ u → u ≤ d → u ^ 2 ≤ K * s → |b| ≤ K * u →
      ‖Y‖ ≤ K ^ 2 * d * u → ‖T - (2 : ℝ) • Y‖ ≤ K * u ^ 2 →
      ‖Z‖ ≤ K ^ 2 * d → ‖X - Z‖ ≤ K * u →
      W = s⁻¹ • X - (b / s ^ 2) • T →
      ‖W - (s⁻¹ • Z - (2 * b / s ^ 2) • Y)‖ ≤ C * u / s ∧ ‖W‖ ≤ C * d / s := by
  let J := K + K ^ 3
  let B₀ := K ^ 2 + 2 * K ^ 4
  have hj : 0 < J := by unfold J; positivity
  have hB : 0 < B₀ := by unfold B₀; positivity
  refine ⟨J + B₀,by positivity,?_⟩
  intro s b u d Y T Z X W hs hu hd hku hb hy ht hz hx hw
  have hd₀ := hu.trans hd
  let V := s⁻¹ • Z - (2 * b / s ^ 2) • Y
  have h (r : ℝ) (hr : 0 ≤ r) (z : E3) (hz' : ‖z‖ ≤ r * u) :
      ‖(b / s) • z‖ ≤ K ^ 2 * r := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hs]
    refine (mul_le_mul (div_le_div_of_nonneg_right hb hs.le) hz'
      (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left hku (mul_nonneg hK.le hr)]
  have h₁ : ‖W - V‖ ≤ J * u / s := by
    rw [le_div_iff₀' hs,← Real.norm_of_nonneg hs.le,← norm_smul]
    have he : s • (W - V) = X - Z - (b / s) • (T - (2 : ℝ) • Y) := by
      unfold V
      rw [hw]
      simp only [smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,
        show s * (b / s ^ 2) = b / s by field_simp,
        show s * (2 * b / s ^ 2) = b / s * 2 by field_simp]
      abel
    rw [he]
    have he' := h (K * u) (by positivity) (T - (2 : ℝ) • Y) (by rwa [mul_assoc,← sq])
    refine (norm_sub_le _ _).trans ((add_le_add hx he').trans_eq ?_)
    unfold J
    ring
  have h₂ : ‖V‖ ≤ B₀ * d / s := by
    rw [le_div_iff₀' hs,← Real.norm_of_nonneg hs.le,← norm_smul]
    have he : s • V = Z - (2 : ℝ) • ((b / s) • Y) := by
      unfold V
      simp only [smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,
        show s * (2 * b / s ^ 2) = 2 * (b / s) by field_simp]
    rw [he]
    have hh : ‖(2 : ℝ) • ((b / s) • Y)‖ ≤ 2 * (K ^ 2 * (K ^ 2 * d)) := by
      rw [norm_smul,Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (h _ (by positivity : 0 ≤ K ^ 2 * d) Y hy) zero_le_two
    refine (norm_sub_le _ _).trans ((add_le_add hz hh).trans_eq ?_)
    unfold B₀
    ring
  constructor
  · exact h₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) hu) hs.le)
  refine (norm_le_norm_sub_add W V).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_div,add_mul J B₀]
  exact div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hd hj.le) _) hs.le

end RemovableSingularityLean.OneSidedCurvature
