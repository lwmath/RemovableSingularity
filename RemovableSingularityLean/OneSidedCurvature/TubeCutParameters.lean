/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutScale
public import RemovableSingularityLean.OneSidedCurvature.MassPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Choice of annuli, scale and exponent

§4. First make the gradient cost small with the harmonic
sum. Then shrink the relative height scale, and finally choose
the exponent small enough for all annuli.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric

theorem tube_cut_parameters {C A L ε : ℝ} (hc : 0 < C) (hA : 0 < A) (hε : 0 < ε) :
    ∃ (n : ℕ) (c η₀ : ℝ), 0 < n ∧ c ∈ Ioc (0 : ℝ) 1 ∧ η₀ ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {ℓ t η : ℝ}, ℓ ∈ Ioc (0 : ℝ) 1 → t ∈ Ioc (0 : ℝ) (c * ℓ) → η ∈ Ioo (0 : ℝ) η₀ →
      t ≤ ℓ ∧ t ≤ 1 / 8 ∧ 6 * L ^ 2 * t ^ 2 ≤ 1 / 8 ∧
      C * ((tubeCutScale n * t) ^ 2 * (1 + Real.log (tubeCutScale n)) +
        2048 / tubeCutSum n) ≤ ε ∧
      ∀ j ≤ n, tubeCutScale j * t ≤ ℓ ∧ η * Real.log (tubeCutScale j) ≤ 1 ∧
        A * (tubeCutScale j * t) ^ 2 ≤ 1 / 8 := by
  obtain ⟨n,hn,hn'⟩ := tube_cut_sum_large (4096 * C / ε)
  have hs := tube_cut_sum_pos hn
  have hh : C * (2048 / tubeCutSum n) < ε := by
    rw [← mul_div_assoc,div_lt_iff₀ hs]
    linarith only [(div_le_iff₀ hε).mp hn',hc]
  let R := tubeCutScale n
  have hr : 2 ≤ R := (tube_cut_scale n).1
  have hr₀ := zero_lt_two.trans_le hr
  have hl := Real.log_pos (one_lt_two.trans_le hr)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 8 ∧ 6 * L ^ 2 * t ^ 2 < 1 / 8 ∧
      C * ((R * t) ^ 2 * (1 + Real.log R) + 2048 / tubeCutSum n) < ε ∧
      A * (R * t) ^ 2 < 1 / 8 := by
    refine (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)).and ?_
    have h₁ : ContinuousAt (fun t : ℝ => 6 * L ^ 2 * t ^ 2) 0 := by fun_prop
    have h₂ : ContinuousAt (fun t : ℝ => C * ((R * t) ^ 2 * (1 + Real.log R) +
        2048 / tubeCutSum n)) 0 := by fun_prop
    have h₃ : ContinuousAt (fun t : ℝ => A * (R * t) ^ 2) 0 := by fun_prop
    exact (h₁.eventually_lt_const (by norm_num)).and
      ((h₂.eventually_lt_const (by simpa using hh)).and (h₃.eventually_lt_const (by norm_num)))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hu
  let c := min 1 (min (d / 2) (1 / R))
  have hcp : 0 < c := by unfold c; positivity
  have hcu : c ≤ 1 := min_le_left _ _
  have hcd : c ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcr : c ≤ 1 / R := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨n,c,min 1 (1 / Real.log R),hn,⟨hcp,hcu⟩,⟨by positivity,min_le_left _ _⟩,?_⟩
  intro ℓ t η hℓ ht hη
  have ht' := ht.1
  have htc := ht.2.trans (mul_le_of_le_one_right hcp.le hℓ.2)
  have htd : t ∈ ball (0 : ℝ) d := by
    rw [mem_ball_zero_iff,Real.norm_of_nonneg ht'.le]
    linarith only [htc,hcd,hd]
  obtain ⟨ht₁,ht₂,ht₃,ht₄⟩ := hd' htd
  refine ⟨ht.2.trans (mul_le_of_le_one_left hℓ.1.le hcu),ht₁.le,ht₂.le,ht₃.le,?_⟩
  intro j hj
  have hjr : tubeCutScale j ≤ R := tube_cut_scale_mono hj
  have hjp := zero_lt_two.trans_le (tube_cut_scale j).1
  have hjt := mul_le_mul_of_nonneg_right hjr ht'.le
  refine ⟨hjt.trans ?_,?_,le_trans ?_ ht₄.le⟩
  · refine (mul_le_mul_of_nonneg_left ht.2 hr₀.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hℓ.1.le ((le_div_iff₀' hr₀).mp hcr)
  · exact (mul_le_mul_of_nonneg_left (Real.log_le_log hjp hjr) hη.1.le).trans
      ((le_div_iff₀ hl).mp (hη.2.le.trans (min_le_right _ _)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjt 2) hA.le


end RemovableSingularityLean.OneSidedCurvature
