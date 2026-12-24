/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxJumpTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the flux without changing the sign of the test term

§5. The divergence identity gives
an upper bound for the difference between the jump and the signed
terms. Only the finite jump is cancelled, so the bound for the
moving curvature integral need not yet be finite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_ray_balance {X Y Z R U V m : ℝ} {J C : ℝ≥0∞}
    (hm : 0 ≤ m) (hu : 0 ≤ U) (hj : E m * J ≤ E U)
    (he : X + Y + Z + R = U - V) (hy : E svAreaFactor * E |Y| ≤ C)
    (hv : E svAreaFactor * E V ≤ C) :
    E svAreaFactor * E (m * J.toReal - X - Z) ≤
      C + C + E svAreaFactor * E |R| := by
  have hh := ENNReal.toReal_le_of_le_ofReal hu hj
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm] at hh
  have h : m * J.toReal - X - Z ≤ |Y| + V + |R| := by
    linarith only [hh,he,le_abs_self Y,le_abs_self R]
  have hb : E (m * J.toReal - X - Z) ≤ E |Y| + E V + E |R| :=
    (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
      (add_le_add ENNReal.ofReal_add_le le_rfl))
  refine (mul_le_mul_right hb _).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add hy hv) le_rfl

theorem flux_ray_absorb {X Z m δ : ℝ} {J C : ℝ≥0∞} (hδ : 0 ≤ δ) (hJ : J < ⊤)
    (h : E svAreaFactor * E (m * J.toReal - X - Z) ≤ C + E svAreaFactor * (E δ * J)) :
    E svAreaFactor * E ((m - δ) * J.toReal - X - Z) ≤ C := by
  by_cases hh : 0 ≤ (m - δ) * J.toReal - X - Z
  · have hi : E svAreaFactor * (E δ * J) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ.ne)
    apply ENNReal.le_of_add_le_add_right hi
    refine le_trans (le_of_eq ?_) h
    rw [← mul_add, show E δ * J = E (δ * J.toReal) by
      rw [ENNReal.ofReal_mul hδ, ENNReal.ofReal_toReal hJ.ne],
      ← ENNReal.ofReal_add hh (mul_nonneg hδ ENNReal.toReal_nonneg)]
    congr 2
    ring
  rw [ENNReal.ofReal_of_nonpos (not_le.mp hh).le,mul_zero]
  exact bot_le

end RemovableSingularityLean.IntrinsicFlux
