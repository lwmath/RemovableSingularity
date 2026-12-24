/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthBump
public import RemovableSingularityLean.RemovalCriteria.GrowthPower
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two cutoffs on a finite dyadic window

§3. Subtract the inner bump from the outer bump. The
derivative on the inner half-open annulus is controlled at its own
scale and the remaining derivative has a fixed outer cost.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Real
open scoped Topology

open Metric Set MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

theorem growth_cutoff :
    ∃ D : ℝ, 0 < D ∧ ∀ {ρ : ℝ} {j : ℕ}, growthRadius j ≤ ρ →
    ∃ ζ : E3 → ℝ, ContDiff ℝ 1 ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ closedBall 0 (2 * ρ) \ {(0:E3)} ∧
      (∀ x, |ζ x| ≤ 1) ∧ (∀ x, growthRadius j ≤ ‖x‖ → ‖x‖ ≤ ρ → ζ x = 1) ∧
      (∀ x ∈ growthAnnulus j, ‖fderiv ℝ ζ x‖ ≤ D / growthRadius j) ∧
      (∀ x ∉ growthAnnulus j, ‖x‖ ≤ ρ → fderiv ℝ ζ x = 0) ∧
      ∀ x, ρ < ‖x‖ → ‖fderiv ℝ ζ x‖ ≤ D / (2 * ρ) := by
  obtain ⟨D,hD,h⟩ := growth_bump
  refine ⟨D,hD,?_⟩
  intro ρ j hj
  let r := growthRadius j
  have hr : 0 < r := exp_pos _
  have hρ : 0 < ρ := hr.trans_le hj
  obtain ⟨f,hf,hfb,hf₁,hf₀,hfd,hfz⟩ := h r hr
  obtain ⟨g,hg,hgb,hg₁,hg₀,hgd,hgz⟩ := h (2 * ρ) (by positivity)
  have ht : tsupport (g - f) ⊆ closedBall 0 (2 * ρ) ∩ {x | r / 2 ≤ ‖x‖} := by
    refine closure_minimal ?_ (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    intro x hx
    change g x - f x ≠ 0 at hx
    have hu : ‖x‖ ≤ 2 * ρ := by
      by_contra! h'
      exact hx (sub_eq_zero.mpr ((hg₀ x h'.le).trans (hf₀ x
        (by unfold r; linarith only [hj,hρ,h'])).symm))
    refine ⟨mem_closedBall_zero_iff.mpr hu,?_⟩
    change r / 2 ≤ ‖x‖
    by_contra! h'
    exact hx (sub_eq_zero.mpr ((hg₁ x (by unfold r at h'; linarith only [hj,hρ,h'])).trans
      (hf₁ x h'.le).symm))
  have hd (x) : fderiv ℝ (g - f) x = fderiv ℝ g x - fderiv ℝ f x :=
    fderiv_sub (hg.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x)
  refine ⟨g - f,hg.sub hf,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (ht.trans inter_subset_left),?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    refine ⟨(ht hx).1,?_⟩
    exact show x ≠ 0 from norm_pos_iff.mp ((half_pos hr).trans_le (ht hx).2)
  · intro x
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith only [(hfb x).1,(hfb x).2,(hgb x).1,(hgb x).2]
  · intro x hx hx'
    rw [Pi.sub_apply,hg₁ x (by linarith only [hx']),hf₀ x hx,sub_zero]
  · intro x hx
    rw [hd,hgz x (Or.inl (by linarith only [hx.2,hj])),zero_sub,norm_neg]
    exact hfd x
  · intro x hx hx'
    have hmem : ‖x‖ ≤ r / 2 ∨ r ≤ ‖x‖ := by
      by_cases h : ‖x‖ ≤ r / 2
      · exact Or.inl h
      exact Or.inr (le_of_not_ge fun h' => hx ⟨lt_of_not_ge h,h'⟩)
    rw [hd,hgz x (Or.inl (by linarith only [hx'])),hfz x hmem,sub_zero]
  · intro x hx
    rw [hd,hfz x (Or.inr (hj.trans hx.le)),sub_zero]
    exact hgd x

end RemovableSingularityLean.RemovalCriteria
