/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeEnergyError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Absorbing the shape error in the angular energy

§4. Keep half the angular coefficient on the left.
The constant is uniform in the cutoff and in the two surfaces.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_energy_absorb {C L c l K : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    (hc : 0 < c) (hl : 0 < l) (hK : 0 ≤ K) {f h d z r : ℝ} :
    let E := z ^ 2 + r ^ 2
    let V := f ^ 2 + h ^ 2
    let H := f + |h|
    let B₀ := K + l + 2 * (18 * C ^ 2 / c + 3 * C * (6 * L + 2))
    f ^ 2 * (K * r ^ 2) - z ^ 2 * (c * d ^ 2 - l * V) +
        3 * (C * H * (2 * z ^ 2 * d + (6 * L + 2) * E * H)) ≤
      B₀ * E * V - c / 2 * (z ^ 2 * d ^ 2) := by
  intro E V H B₀
  have he : z ^ 2 ≤ E := le_add_of_nonneg_right (sq_nonneg _)
  have he' : r ^ 2 ≤ E := le_add_of_nonneg_left (sq_nonneg _)
  have hv : f ^ 2 ≤ V := le_add_of_nonneg_right (sq_nonneg _)
  have hV : 0 ≤ V := (sq_nonneg f).trans hv
  have hE : 0 ≤ E := (sq_nonneg z).trans he
  have hH : H ^ 2 ≤ 2 * V := by
    unfold H V
    nlinarith only [sq_nonneg (f - |h|),sq_abs h]
  have hsq : 6 * C * H * d ≤ c / 2 * d ^ 2 + 18 * C ^ 2 / c * H ^ 2 := by
    field_simp
    nlinarith only [sq_nonneg (c * d - 6 * C * H)]
  have hmain := mul_le_mul_of_nonneg_left hsq (sq_nonneg z)
  have h₁ : f ^ 2 * (K * r ^ 2) ≤ V * (K * E) := by gcongr
  have h₂ : z ^ 2 * (l * V) ≤ E * (l * V) := by gcongr
  have h₃ : z ^ 2 * (18 * C ^ 2 / c * H ^ 2) ≤ E * (18 * C ^ 2 / c * (2*V)) := by gcongr
  have h₄ := mul_le_mul_of_nonneg_left hH (show 0 ≤ 3 * C * (6 * L + 2) * E by positivity)
  unfold B₀
  linarith only [hmain,h₁,h₂,h₃,h₄]

end RemovableSingularityLean.OneSidedCurvature
