/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two scalar error bounds for the projected shape

§4. Here u bounds the tilt and height, and d bounds
the norms of the two shape operators being compared.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set
open InnerProductSpace
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Op" => E3 →L[ℝ] E3

variable {R A L T : Op} {K d a b : ℝ}

theorem tube_iso_cost (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R A L T : Op} {d u : ℝ},
      ‖R‖ ≤ K → ‖A‖ ≤ K → ‖T‖ ≤ d → ‖L‖ ≤ d → 0 ≤ u →
      ‖A - R‖ ≤ K * u → ‖L - T‖ ≤ K * u * (1 + d) → ∀ v : E3,
      let Z := ∑ i, ⟪R (L (A (b₃ i))),L (b₃ i)⟫
      let Z₀ := ∑ i, ⟪R (T (R (b₃ i))),T (b₃ i)⟫
      let X := ⟪R (L (A v)),L (A v)⟫
      let X₀ := ⟪R (T (R v)),T (R v)⟫
      |Z - Z₀| ≤ C * u * (1 + d) * d ∧
        |X - X₀| ≤ C * u * (1 + d) * d * ‖v‖ ^ 2 := by
  let J := K ^ 2 + K
  let C₁ := 3 * (K * J + K ^ 3)
  let C₂ := 2 * K ^ 2 * J
  have hJ : 0 < J := by unfold J; positivity
  have h₁ : 0 < C₁ := by unfold C₁; positivity
  have h₂ : 0 < C₂ := by unfold C₂; positivity
  refine ⟨C₁ + C₂,by positivity,?_⟩
  intro R A L T d u hR hA hT hL hu ha hb v Z Z₀ X X₀
  have hd := (norm_nonneg _).trans hT
  obtain ⟨hz,hx⟩ := tube_iso_perturb hR hA hT hL ha hb v
  have hj : K * u * (1 + d) * K + d * (K * u) ≤ J * u * (1 + d) := by
    unfold J
    linarith only [mul_nonneg hK.le hu]
  constructor
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hK.le) hd
    refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right h₂.le : C₁ ≤ C₁ + C₂) hu) (by positivity)) hd))
    unfold C₁
    linarith only [hh]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2 * K))
    (by positivity : 0 ≤ d * K)) (sq_nonneg ‖v‖)
  refine hx.trans (hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left h₁.le : C₂ ≤ C₁ + C₂) hu) (by positivity)) hd) (sq_nonneg ‖v‖))))
  unfold C₂
  exact le_of_eq (by ring)

end RemovableSingularityLean.OneSidedCurvature
