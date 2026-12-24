/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRamp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Decreasing tests for low heights

§4. Apply the positive-part ramp to the height gap.
At any point strictly below the threshold the negative derivative is
eventually one. The bound by the negative derivative holds at all scales.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology

theorem tube_low_ramp {s τ : ℝ} (hs : 0 < s) (ht : 0 ≤ τ) :
    ∃ q r : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ 1 (q n) ∧ Continuous (r n) ∧
        ∀ t, HasDerivAt (q n) (-r n t) t) ∧
      (∀ n t, s ≤ t + τ → q n t = 0 ∧ r n t = 0) ∧
      ∀ t, 0 ≤ t → t + τ < s → Tendsto (fun n => r n t) atTop (𝓝 1) ∧
        ∀ n, 0 ≤ r n t ∧ r n t ≤ 1 ∧ |q n t| ≤ s * r n t := by
  let δ (n : ℕ) := s * (1 / ((n : ℝ) + 1))
  let g (t : ℝ) := s - (t + τ)
  have hd (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hd₀ : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
  have hg : ContDiff ℝ 1 g := contDiff_const.sub (contDiff_id.add contDiff_const)
  refine ⟨fun n => tubeRamp (δ n) ∘ g,fun n => tubeSlope (δ n) ∘ g,?_,?_,?_⟩
  · intro n
    refine ⟨(tube_ramp_c1 (hd n)).comp hg,?_,?_⟩
    · have he : deriv (tubeRamp (δ n)) = tubeSlope (δ n) :=
        funext fun t => (tube_ramp_diff (hd n) t).deriv
      change Continuous (tubeSlope (δ n) ∘ g)
      rw [← he]
      exact (contDiff_one_iff_deriv.mp (tube_ramp_c1 (hd n))).2.comp hg.continuous
    intro t
    have hg' : HasDerivAt g (-1) t := ((hasDerivAt_id' t).add_const τ).const_sub s
    simpa only [Function.comp_apply,mul_neg_one] using
      (tube_ramp_diff (hd n) (g t)).comp t hg'
  · intro n t h
    have h' : g t ≤ 0 := sub_nonpos.mpr h
    simp only [Function.comp_apply,tubeRamp,tubeSlope,ite_eq_left h',and_self]
  intro t ht₀ ht₁
  refine ⟨?_,?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd₀.eventually (gt_mem_nhds (show 0 < g t from sub_pos.mpr ht₁))]
      with n hn
    exact (tube_slope_one (hd n) hn.le).symm
  intro n
  obtain ⟨h₀,h₁,h₂,h₃⟩ := tube_ramp_bounds (hd n) (g t)
  refine ⟨h₀,h₁,?_⟩
  simp only [Function.comp_apply,abs_of_nonneg h₂]
  exact h₃.trans (mul_le_mul_of_nonneg_right (sub_le_self s (add_nonneg ht₀ ht)) h₀)

end RemovableSingularityLean.OneSidedCurvature
