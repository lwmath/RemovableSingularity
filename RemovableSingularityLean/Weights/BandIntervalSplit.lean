/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Separating the two moving endpoints of a bias interval
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
variable {U : Set E3} {x : E3} {f : E3 → ℝ → ℝ} {a b : E3 → ℝ} {A B : Form}

theorem band_interval_split {g : ℝ → ℝ} (hc : ContinuousOn g I₀)
    {p q r t : ℝ} (hp : p ∈ I₀) (hq : q ∈ I₀) (hr : r ∈ I₀) (ht : t ∈ I₀) :
    (∫ v in r..t, g v) =
      (∫ v in p..q, g v) + (∫ v in q..t, g v) - ∫ v in p..r, g v := by
  have hi {l h : ℝ} (hl : l ∈ I₀) (hh : h ∈ I₀) : IntervalIntegrable g volume l h :=
    (hc.mono (uIcc_subset_Icc hl hh)).intervalIntegrable
  rw [intervalIntegral.integral_add_adjacent_intervals (hi hp hq) (hi hq ht),eq_sub_iff_add_eq,
    add_comm,intervalIntegral.integral_add_adjacent_intervals (hi hp hr) (hi hr ht)]

end RemovableSingularityLean.Weights
