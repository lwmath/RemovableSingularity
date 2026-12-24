/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMassAdjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Scaled error in the transported mass field
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

local notation "Op" => E3 →L[ℝ] E3

theorem band_mass_cost {P Q : Op} {u w R T : E3} {b c d γ D A : ℝ}
    (hd : 0 ≤ d) (hθ : |θ| ≤ 1) (hℓ : 0 < ℓ) (hu : ℓ ≤ 1) (hγ : γ ≤ 1)
    (hb : |b-c| ≤ 10*ℓ) (hc : |c| ≤ 2) (hp : ‖P‖ ≤ 2) (hq : ‖Q‖ ≤ 2)
    (hD : ‖P-Q‖ ≤ D * ℓ^γ) (hB : d * ‖u‖ ≤ B) (hA : d * ‖u-w‖ ≤ A * ℓ^γ)
    (hR : d * ‖R-T‖ ≤ 6*ℓ) :
    d * ‖(b • P.adjoint u - θ • R) - (c • Q.adjoint w - θ • T)‖ ≤
      (20*B + 2*(D*B + 2*A) + 6) * ℓ^γ := by
  have he : (b • P.adjoint u - θ • R) - (c • Q.adjoint w - θ • T) =
      (b • P.adjoint u - c • Q.adjoint w) - θ • (R-T) := by module
  have h₀ : ℓ ≤ ℓ^γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hℓ hu hγ
  rw [he]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (band_adjoint_change) le_rfl)) hd).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hD₀ := (norm_nonneg _).trans hD
  calc
    _ = |b-c| * (‖P‖ * (d*‖u‖)) + |c| * (‖P-Q‖ * (d*‖u‖) + ‖Q‖ * (d*‖u-w‖)) +
        |θ| * (d*‖R-T‖) := by ring
    _ ≤ 10*ℓ^γ * (2 * B) + 2 * (D*ℓ^γ * B + 2 * (A*ℓ^γ)) + 1 * (6*ℓ^γ) := by
      exact add_le_add (add_le_add (mul_le_mul (hb.trans (by linarith only [h₀]))
        (mul_le_mul hp hB (by positivity) zero_le_two) (by positivity) (by positivity))
        (mul_le_mul hc (add_le_add (mul_le_mul hD hB (by positivity) hD₀)
          (mul_le_mul hq hA (by positivity) zero_le_two)) (by positivity) zero_le_two))
        (mul_le_mul hθ (hR.trans (by linarith only [h₀])) (by positivity) zero_le_one)
    _ = _ := by ring


end RemovableSingularityLean.Weights
