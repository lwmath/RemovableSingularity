/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathPrevious
public import RemovableSingularityLean.Weights.BandPathRadial
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing between the shifted and unshifted gradients in the induction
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

theorem band_shift_bound (hs : embedded_surface S) (hx : x ∈ S) (hr : 0 < ‖x‖)
    {α β : ℝ} (h : |α-β| ≤ 1) (hb : relativeCurvatureRadius S x * ‖bandZ S W α x‖ ≤ B) :
    relativeCurvatureRadius S x * ‖bandZ S W β x‖ ≤ B+1 := by
  have he : bandZ S W β x = bandZ S W α x + (α-β) • bandR S x := by unfold bandZ; module
  have hd : 0 ≤ relativeCurvatureRadius S x := div_nonneg ENNReal.toReal_nonneg hr.le
  have hd' : relativeCurvatureRadius S x ≤ 1 := (div_le_iff₀ hr).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hr]))
  have hrad : ‖bandR S x‖ ≤ 1 := by
    rw [band_radial_projection hs hx hr]
    exact (tube_proj_le (norm_gapBaseNormal hs hx) _).trans_eq (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne'])
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd).trans ?_
  rw [mul_add,norm_smul,Real.norm_eq_abs]
  exact add_le_add hb ((mul_le_of_le_one_left (by positivity) hd').trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans hrad))

theorem band_shift_change {x y : E3} {α β γ d C : ℝ}
    (hd : 0 ≤ d) (h : |α-β| ≤ 1) (hℓ : 0 < ℓ) (hu : ℓ ≤ 1) (hγ : γ ≤ 1)
    (hr : d * ‖bandR S x - bandR S y‖ ≤ 6*ℓ)
    (hb : d * ‖bandZ S W α x - bandZ S W α y‖ ≤ C * ℓ^γ) :
    d * ‖bandZ S W β x - bandZ S W β y‖ ≤ (C+6)*ℓ^γ := by
  have he : bandZ S W β x - bandZ S W β y = bandZ S W α x - bandZ S W α y +
      (α-β) • (bandR S x - bandR S y) := by unfold bandZ; module
  have h₀ : ℓ ≤ ℓ^γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hℓ hu hγ
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd).trans ?_
  rw [mul_add,norm_smul,Real.norm_eq_abs,add_mul]
  exact add_le_add hb ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h)
    hd).trans (hr.trans (by linarith only [h₀])))


end RemovableSingularityLean.Weights
