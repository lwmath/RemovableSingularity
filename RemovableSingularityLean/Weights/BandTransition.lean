/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The smooth transition of the moment exponent

§6. Average a monotone smooth transition over an interval
of length one half. Its derivative is twice an increment bounded
by one.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory
open scoped Topology ContDiff Interval

theorem band_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    let F := fun x => ∫ t in (0:ℝ)..x, f t
    ContDiff ℝ ∞ F ∧ ∀ x, HasDerivAt F (f x) x := by
  intro F
  have hd (x) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have he : deriv F = f := funext fun x => (hd x).deriv
  exact ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,he.symm ▸ hf⟩,hd⟩

theorem band_transition :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Monotone φ ∧
      (∀ x, x ≤ -1 → φ x = 0) ∧ (∀ x, 0 ≤ x → φ x = 1) ∧
      ∀ x, deriv φ x ≤ 2 := by
  let f := fun x : ℝ => smoothTransition (2*x+1)
  have hc : ContDiff ℝ ∞ f := smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)
  let F := fun x => ∫ t in (0:ℝ)..x, f t
  obtain ⟨hF,hd⟩ := band_primitive hc
  let φ := fun x => 2 * (F (x+1/2) - F x)
  have hs : ContDiff ℝ ∞ φ :=
    contDiff_const.mul ((hF.comp (contDiff_id.add contDiff_const)).sub hF)
  have hder (x) : deriv φ x = 2 * (f (x+1/2) - f x) := by
    have hh := ((((hd (x+1/2)).comp x ((hasDerivAt_id' x).add_const (1/2))).sub
      (hd x)).const_mul 2).deriv
    rw [mul_one] at hh
    exact hh
  have he (x c : ℝ) (h : ∀ t ∈ Icc x (x+1/2), f t = c) : φ x = c := by
    have hh : (∫ t in x..x+1/2, f t) = ∫ _ in x..x+1/2, c :=
      intervalIntegral.integral_congr (by rw [uIcc_of_le (by linarith)];exact h)
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.continuous.intervalIntegrable 0 x) (hc.continuous.intervalIntegrable x (x+1/2))
    rw [hh,intervalIntegral.integral_const,smul_eq_mul] at hsum
    unfold φ F
    linarith only [hsum]
  refine ⟨φ,hs,monotone_of_deriv_nonneg (hs.differentiable (by simp)) ?_,?_,?_,?_⟩
  · intro x
    rw [hder]
    exact mul_nonneg zero_le_two (sub_nonneg.mpr (smoothTransition.monotone
      (by linarith : 2*x+1 ≤ 2*(x+1/2)+1)))
  · intro x hx
    exact he x 0 fun t ht => smoothTransition.zero_of_nonpos (by linarith only [hx,ht.2])
  · intro x hx
    exact he x 1 fun t ht => smoothTransition.one_of_one_le (by linarith only [hx,ht.1])
  intro x
  rw [hder]
  unfold f
  linarith only [smoothTransition.nonneg (2*x+1),smoothTransition.le_one (2*(x+1/2)+1)]

end RemovableSingularityLean.Weights
