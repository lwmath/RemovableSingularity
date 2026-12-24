/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareLater
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two profiles and the exponential saving in the exceptional estimate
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

open scoped ENNReal
local notation "E" => ENNReal.ofReal
variable {α ε c J D H η τ : ℝ} {k φ : ℝ → ℝ} {j : ℕ}

theorem band_rare_profile {s L P : ℝ} (hl : bandCutoff L ≤ s)
    (hs : s ≤ 1) (hη : η ≤ 1) (hp : P ≤ s ^ (-η)) :
    s ^ (-2 : ℝ) * P ≤ exp ((3/1000)*L) := by
  have hh : 0 < bandCutoff L := exp_pos _
  have hs' := hh.trans_le hl
  refine (mul_le_mul_of_nonneg_left hp (rpow_nonneg hs'.le _)).trans ?_
  rw [← rpow_add hs']
  refine (rpow_le_rpow_of_exponent_ge hs' hs
    (by linarith only [hη] : (-3:ℝ) ≤ -2 + -η)).trans ?_
  refine (rpow_le_rpow_of_nonpos hh hl (by norm_num : (-3:ℝ) ≤ 0)).trans_eq ?_
  rw [bandCutoff,← exp_mul]
  congr 1
  ring

theorem band_rare_both {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    {s L L' : ℝ} (hs : bandCutoff L ≤ s) (hu : s ≤ 1) (hL : 0 ≤ L')
    (hη : η ∈ Ioc (0:ℝ) 1) {χ : ℝ} (hχ : |χ| ≤ 1) :
    χ ^ 2 ≤ s ^ (-η) ∧ χ ^ 2 * bandPsi φ η (bandCutoff L' / 1000) s ≤ s ^ (-η) := by
  have hs' : 0 < s := lt_of_lt_of_le (exp_pos _) hs
  have ht : 0 < bandCutoff L' := exp_pos _
  have ht' : bandCutoff L' ≤ 1 := exp_le_one_iff.mpr (by linarith only [hL])
  have hχ' : χ ^ 2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hχ 2
  have H := band_psi_bounds hc hm hl hr hη.1
    (show 0 < bandCutoff L' / 1000 by positivity) hs' hu (by linarith only [ht'])
  refine ⟨hχ'.trans ?_,(mul_le_of_le_one_left
    ((rpow_nonneg hs'.le _).trans H.1) hχ').trans H.2⟩
  simpa only [Real.rpow_zero] using rpow_le_rpow_of_exponent_ge hs' hu (neg_nonpos.mpr hη.1.le)

theorem band_rare_limit {d : ℝ} (hd : 0 < d)
    (h : (1+θ)*(1/20) + 2*c + 3/1000 < 1) (K J : ℝ) :
    Tendsto (fun M : ℝ =>
      let L := d*M
      exp (2*c*L) * exp ((3/1000)*L) *
        (K * M / bandLength L * exp (-L + 2*J + θ*(1/20)*L))) atTop (𝓝 0) := by
  let b := (1-((1+θ)*(1/20) + 2*c + 3/1000)) * d
  have hb : 0 < b := mul_pos (sub_pos.mpr h) hd
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).const_mul (K * exp (2*J))
  rw [mul_zero] at H
  refine H.congr ?_
  intro M
  dsimp only
  rw [Real.rpow_one,bandLength,div_eq_mul_inv (K*M),← exp_neg]
  calc
    _ = K*M * (exp (2*J) * exp (-b*M)) := by ring
    _ = K*M * (exp (2*c*(d*M)) * exp ((3/1000)*(d*M)) *
        (exp (-(-(1/20)*(d*M))) * exp (-(d*M)+2*J+θ*(1/20)*(d*M)))) := by
      simp only [← exp_add]
      unfold b
      congr 2
      ring
    _ = _ := by ring


end RemovableSingularityLean.Weights
