/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTransition
import Mathlib.Tactic.Linarith

/-!
# Integral bounds for the transition of the logarithmic slope

§6. The primitive is the identity on the
positive axis and loses at most one on the negative axis.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory
open scoped Topology ContDiff Interval

theorem band_primitive_bounds {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1) :
    let F := fun x => ∫ t in (0:ℝ)..x, φ t
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, 0 ≤ x → F x = x) ∧
    (∀ x, x ≤ 0 → x ≤ F x ∧ F x ≤ 0) ∧ ∀ x, -1 ≤ F x := by
  intro F
  have hh (x) : 0 ≤ φ x ∧ φ x ≤ 1 := by
    constructor
    · rcases le_total x (-1) with hx|hx
      · exact (hl x hx).ge
      exact (hl _ le_rfl).symm.le.trans (hm hx)
    rcases le_total 0 x with hx|hx
    · exact (hr x hx).le
    exact (hm hx).trans_eq (hr _ le_rfl)
  have he (x) (hx : 0 ≤ x) : F x = x := by
    have h : F x = ∫ _ in (0:ℝ)..x, (1:ℝ) :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le hx]
        exact fun t ht => hr t ht.1)
    rw [h,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]
  have hb (x) (hx : x ≤ 0) : x ≤ F x ∧ F x ≤ 0 := by
    have h₁ : 0 ≤ ∫ t in x..0, φ t :=
      intervalIntegral.integral_nonneg_of_forall hx fun t => (hh t).1
    have h₂ : (∫ t in x..0, φ t) ≤ ∫ _ in x..0, (1:ℝ) :=
      intervalIntegral.integral_mono_on hx (hc.continuous.intervalIntegrable _ _)
        intervalIntegrable_const (fun t _ => (hh t).2)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h₂
    unfold F
    rw [intervalIntegral.integral_symm]
    exact ⟨by linarith only [h₂],neg_nonpos.mpr h₁⟩
  refine ⟨hh,he,hb,?_⟩
  intro x
  rcases le_total 0 x with h|h
  · rw [he x h]
    linarith only [h]
  rcases le_total (-1) x with h'|h'
  · exact h'.trans (hb x h).1
  have hz : (∫ t in (-1:ℝ)..x, φ t) = ∫ _ in (-1:ℝ)..x, (0:ℝ) :=
    intervalIntegral.integral_congr (by
      rw [uIcc_of_ge h']
      exact fun t ht => hl t ht.2)
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.continuous.intervalIntegrable 0 (-1)) (hc.continuous.intervalIntegrable (-1) x)
  rw [hz,intervalIntegral.integral_zero,add_zero] at hs
  exact (hb (-1) (by norm_num)).1.trans_eq hs

end RemovableSingularityLean.Weights
