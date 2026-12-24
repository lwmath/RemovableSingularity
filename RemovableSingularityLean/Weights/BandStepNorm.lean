/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandJumpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted norm inequality for the projected recurrence

§6. Keep the decrement on the error term, and
charge the terminal coefficient at most one radial unit.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}

theorem band_step_norm {d K : ℝ} {Z I D r R : E3}
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hk : K ∈ Icc (0:ℝ) 1)
    (hz : d * ‖Z‖ ≤ B) (hi : d * ‖I‖ ≤ 2 * B) (hD : d * ‖D‖ ≤ C)
    (hr : d * ‖r‖ ≤ 1) (he : d * ‖R‖ ≤ ε) :
    d * ‖Z - c • I + (c*θ) • D + (c*θ*K) • r + c • R‖ ≤
      (1+2*c)*B + (C+1)*c*θ + c*ε := by
  have hh : ‖Z - c • I + (c*θ) • D + (c*θ*K) • r + c • R‖ ≤
      ‖Z‖ + ‖c • I‖ + ‖(c*θ) • D‖ + ‖(c*θ*K) • r‖ + ‖c • R‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have hk₀ := hk.1
  have ht : K * (d * ‖r‖) ≤ 1 :=
    (mul_le_of_le_one_left (mul_nonneg hd (norm_nonneg _)) hk.2).trans hr
  simp only [norm_smul,Real.norm_of_nonneg hc,Real.norm_of_nonneg (mul_nonneg hc hθ),
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc hθ) hk₀)] at hh
  refine (mul_le_mul_of_nonneg_left hh hd).trans ?_
  linarith only [hz,mul_le_mul_of_nonneg_left hi hc,
    mul_le_mul_of_nonneg_left hD (mul_nonneg hc hθ),
    mul_le_mul_of_nonneg_left ht (mul_nonneg hc hθ),mul_le_mul_of_nonneg_left he hc]

end RemovableSingularityLean.Weights
