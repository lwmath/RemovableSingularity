/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogHeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The logarithmic weight as part of the cutoff

§4. Estimate the two cross terms against the recovered
tangential gradient energy. The square of the flux error costs the
fourth power of tilt divided by the squared height.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

private theorem tube_weight_cross {l C K : ℝ} (hl : 0 < l) (hC : 0 < C) (hK : 0 < K) :
    ∃ E : ℝ, 0 < E ∧ ∀ (u t v d q : ℝ),
      2 * K * u * t * v + C * (1 + q) * (u ^ 2 * t + 2 * u * v) + C * u ^ 2 * (1 + d ^ 2) ≤
        l / 2 * u ^ 2 * t ^ 2 + E * (u ^ 2 * (1 + d ^ 2 + q ^ 2) + v ^ 2) := by
  let R := C ^ 2 / l + C
  have hR : 0 < R := by unfold R; positivity
  refine ⟨2 * R + C + 4 * K ^ 2 / l + C,by positivity,?_⟩
  intro u t v d q
  have h₁ : 2 * K * u * t * v ≤ l / 4 * u ^ 2 * t ^ 2 + 4 * K ^ 2 / l * v ^ 2 := by
    field_simp
    linarith only [sq_nonneg (l * u * t - 4 * K * v)]
  have h₂ : C * (1 + q) * (u ^ 2 * t + 2 * u * v) ≤
      l / 4 * u ^ 2 * t ^ 2 + R * (u * (1 + q)) ^ 2 + C * v ^ 2 := by
    unfold R
    field_simp
    linarith only [sq_nonneg (l * u * t - 2 * C * u * (1 + q)),
      mul_nonneg (mul_pos hl hC).le (sq_nonneg (u * (1 + q) - v))]
  have h₃ : (u * (1 + q)) ^ 2 ≤ 2 * (u ^ 2 * (1 + d ^ 2 + q ^ 2) + v ^ 2) := by
    linarith only [sq_nonneg (u * (1 - q)),sq_nonneg (u * d),sq_nonneg v]
  let Z := u ^ 2 * (1 + d ^ 2 + q ^ 2) + v ^ 2
  have h₄ : u ^ 2 * (1 + d ^ 2) ≤ Z := by unfold Z; linarith only [sq_nonneg (u*q),sq_nonneg v]
  have h₅ : v ^ 2 ≤ Z := le_add_of_nonneg_left (by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 4 * K ^ 2 / l + C)
  have h₇ := mul_le_mul_of_nonneg_left h₄ hC.le
  unfold Z at h₆ h₇
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hR.le,h₆,h₇]

theorem tube_weight_test {l C K : ℝ} (hl : 0 < l) (hC : 0 < C) (hK : 0 < K) :
    ∃ E : ℝ, 0 < E ∧ ∀ {χ m d q z c : ℝ} {b V : E3} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ},
      0 ≤ m → 0 ≤ q → l * ‖b‖ ^ 2 ≤ P b b → |P b V| ≤ K * ‖b‖ * ‖V‖ →
      let G := χ ^ 2 • (m • b) + (2 * χ * m) • V
      χ ^ 2 * m * (l / 4 * ‖b‖ ^ 2 + c * z ^ 2) -
        E * m * (χ ^ 2 * (1 + d ^ 2 + q ^ 2) + ‖V‖ ^ 2) ≤
        P b G - C * (1 + q) * ‖G‖ + χ ^ 2 * m * (c * z ^ 2 - l / 4 * ‖b‖ ^ 2 -
          C * (1 + d ^ 2)) := by
  obtain ⟨E,hE,hcross⟩ := tube_weight_cross hl hC hK
  refine ⟨E,hE,?_⟩
  intro χ m d q z c b V P hm hq hp hK' G
  have hG : ‖G‖ ≤ χ ^ 2 * (m * ‖b‖) + 2 * |χ| * m * ‖V‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,abs_of_nonneg (sq_nonneg χ),
      abs_mul,abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hV : -(χ * P b V) ≤ |χ| * (K * ‖b‖ * ‖V‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hK' (abs_nonneg _)
  have hu := hcross |χ| ‖b‖ ‖V‖ d q
  rw [sq_abs] at hu
  rw [show P b G = χ ^ 2 * (m * P b b) + (2 * χ * m) * P b V by
    simp only [G,map_add,map_smul,smul_eq_mul]]
  linarith only [mul_le_mul_of_nonneg_left hu hm,mul_le_mul_of_nonneg_left hV hm,
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ χ ^ 2 * m),
    mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ C * (1 + q))]


end RemovableSingularityLean.OneSidedCurvature
