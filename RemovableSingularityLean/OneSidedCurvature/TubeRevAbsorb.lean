/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRevRight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Absorption of the high-tilt bands

§4. Choose the tilt threshold and the small coefficient
before the relative height scale. Only multiplication by finite
constants is used, allowing an infinite outer energy.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

theorem tube_rev_absorb {p C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) :
    ∃ δ ε : ℝ, δ ∈ Ioc (0 : ℝ) 1 ∧ 0 < ε ∧
    ∀ {I J M T : ℝ≥0∞} {N : ℕ} {u w b : ℕ → ℝ≥0∞},
      I ≤ J →
      T ≤ E δ * I + M + E ((2 : ℝ) ^ (p + 3)) *
        ∑ j ∈ Finset.range N, b j * u j →
      (∀ j ∈ Finset.range N, u j ≤ E ε * w j) →
      (∑ j ∈ Finset.range N, b j * w j) ≤ E C * J →
      T ≤ E θ * J + M := by
  let A := (2 : ℝ) ^ (p + 3)
  have hA : 0 < A := by unfold A; positivity
  let δ := min (θ / 2) 1
  let ε := θ / (2 * A * C)
  have hd : 0 < δ := by unfold δ; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hcoef : δ + A * (ε * C) ≤ θ := by
    have hu : A * (ε * C) = θ / 2 := by unfold ε; field_simp
    rw [hu]
    linarith only [show δ ≤ θ / 2 from min_le_left _ _]
  refine ⟨δ,ε,⟨hd,min_le_right _ _⟩,he,?_⟩
  intro I J M T N u w b hi ht hu hw
  have hsum : (∑ j ∈ Finset.range N, b j * u j) ≤ E ε * (E C * J) := by
    refine le_trans ?_ (mul_le_mul_right hw _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [mul_left_comm (E ε)]
    exact mul_le_mul_right (hu j hj) _
  refine ht.trans ((add_le_add (add_le_add (mul_le_mul_right hi _) le_rfl)
    (mul_le_mul_right hsum _)).trans ?_)
  rw [add_right_comm,← mul_assoc (E ε),← mul_assoc (E A),← add_mul,
    ← ENNReal.ofReal_mul he.le,← ENNReal.ofReal_mul hA.le,
    ← ENNReal.ofReal_add hd.le (by positivity)]
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _) le_rfl


end RemovableSingularityLean.OneSidedCurvature
