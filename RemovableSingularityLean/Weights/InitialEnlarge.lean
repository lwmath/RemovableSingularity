/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialComparable
public import RemovableSingularityLean.Weights.InitialLower
import Mathlib.Tactic.Linarith

/-!
# Logarithmic enlargement for the moment estimate

§6. Four extra units on each side suffice. This padding
is fixed before choosing the scales and also works on the tails.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal

theorem initial_small {ρ : ℝ} (hρ : 0 < ρ) (b : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M b, 0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ ‖x‖ ≤ ρ := by
  filter_upwards [eventually_ge_atTop (2 * (b - log (min 1 ρ)))] with M hM
  intro x hx
  obtain ⟨hn,hl,_⟩ := hx
  refine ⟨hn,le_min_iff.mp ?_⟩
  apply (log_le_log_iff hn (lt_min zero_lt_one hρ)).mp
  unfold logRadius at hl
  linarith only [hl,hM]

theorem initial_enlarge {M b : ℝ} {x y : E3} {j : ℕ}
    (hx : x ∈ initialBand M b) (hj : x ∈ growthAnnulus j) (hy : y ∈ initialWide j) :
    y ∈ initialBand M (b + 4) ∧ |logRadius x - M| - 4 ≤ |logRadius y - M| := by
  obtain ⟨_,hl,hu⟩ := initial_annulus hj
  obtain ⟨hn,hd⟩ := initial_wide_log hy
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  have hc := log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
  have he : |logRadius x - logRadius y| ≤ 4 :=
    abs_le.mpr ⟨by linarith only [hl,h₂],by linarith only [hu,h₁,hc]⟩
  exact ⟨⟨hn,by linarith only [hx.2.1,hu,h₁,hc],by linarith only [hx.2.2,hl,h₂]⟩,
    by linarith only [he,abs_sub_le (logRadius x) (logRadius y) M]⟩

end RemovableSingularityLean.Weights
