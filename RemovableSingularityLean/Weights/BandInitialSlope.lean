/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialGradient
public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Variation of the initial radial multiplier, uniformly in the level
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

theorem band_initial_slope (r s : ℝ) :
    |r / √(1+r^2) - s / √(1+s^2)| ≤ 2 * |r-s| := by
  let f := fun t : ℝ => √(1+t^2)
  have he (t) : f t ^ 2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hp (t) : 0 < f t := by unfold f; positivity
  have ha (t) : |t| ≤ f t := Real.le_sqrt_of_sq_le
    (by rw [sq_abs]; exact le_add_of_nonneg_left zero_le_one)
  have hb : 1 ≤ f r := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg r])
  have hd : |f r - f s| ≤ |r-s| := by
    apply (mul_le_mul_iff_left₀ (add_pos (hp r) (hp s))).mp
    have hh : (f r - f s) * (f r + f s) = (r-s)*(r+s) := by
      linarith only [he r,he s]
    conv_lhs => rhs; rw [← abs_of_pos (add_pos (hp r) (hp s))]
    rw [← abs_mul,hh,abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (ha _) (ha _))) (abs_nonneg _)
  have h₀ : |s / f s| ≤ 1 := by
    rw [abs_div,abs_of_pos (hp s),div_le_one (hp s)]
    exact ha _
  change |r / f r - s / f s| ≤ _
  rw [show r / f r - s / f s = ((r-s) - (f r - f s)*(s/f s))/f r by
    have hr := hp r
    have hs := hp s
    field_simp
    ring,abs_div,abs_of_pos (hp r)]
  refine (div_le_self (abs_nonneg _) hb).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul,two_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) h₀).trans hd)

theorem band_initial_log {y : E3} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2) (hd : ‖x - y‖ ≤ ℓ * ‖x‖) :
    |(logRadius x - M) - (logRadius y - M)| ≤ 2*ℓ := by
  have hh := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hd)
  have h₀ : ‖x‖ ≤ 2*‖y‖ := by linarith only [hh.2,mul_le_mul_of_nonneg_right hu hx.le]
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  have h₃ : ‖x‖ / ‖y‖ ≤ 1+2*ℓ := (div_le_iff₀ hy).mpr
    (by linarith only [hh.2,mul_le_mul_of_nonneg_left h₀ hℓ])
  have h₄ : ‖y‖ / ‖x‖ ≤ 1+ℓ := (div_le_iff₀ hx).mpr (by linarith only [hh.1])
  unfold logRadius
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hℓ]


end RemovableSingularityLean.Weights
