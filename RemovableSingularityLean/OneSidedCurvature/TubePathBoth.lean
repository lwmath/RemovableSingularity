/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubePathChain
import Mathlib.Tactic.Linarith

/-!
# Lifts on the forward and reverse time intervals

§6. The radius hypothesis is only needed on the base.
For the reverse lift it holds because the lifted path on the
base has speed at most 1 + ξ and starts at the same center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set
open scoped ENNReal NNReal

/-- The two time intervals of the lift argument, with the pointwise
relation always written in the order (base point, upper point). -/
@[expose] def tubeBandPaths (T : Set E3) (x y : E3) (σ ξ : ℝ) (L : ℝ≥0)
    (R : E3 → E3 → Prop) : Prop :=
  (∀ s ∈ Icc 0 ((1 - ξ) * σ), ∀ γ : ℝ → E3, γ 0 = x →
    MapsTo γ (Icc 0 s) T → LipschitzOnWith 1 γ (Icc 0 s) →
    ∃ η : ℝ → E3, η 0 = y ∧ MapsTo η (Icc 0 s) T ∧
      LipschitzOnWith L η (Icc 0 s) ∧ ∀ t ∈ Icc 0 s, R (γ t) (η t)) ∧
  ∀ s ∈ Icc 0 ((1 - 2 * ξ) * σ), ∀ γ : ℝ → E3, γ 0 = y →
    MapsTo γ (Icc 0 s) T → LipschitzOnWith 1 γ (Icc 0 s) →
    ∃ η : ℝ → E3, η 0 = x ∧ MapsTo η (Icc 0 s) T ∧
      LipschitzOnWith L η (Icc 0 s) ∧ ∀ t ∈ Icc 0 s, R (η t) (γ t)

theorem tube_path_both {T : Set E3} {x y : E3} {L : ℝ≥0} {σ ξ r : ℝ}
    {N : ℕ} {R : ℕ → E3 → E3 → Prop}
    (hσ : 0 < σ) (hξ : 0 < ξ) (hr : 0 < r) (hL : (L : ℝ) ≤ 1 + ξ)
    (hx : x ∈ T) (hy : y ∈ T) (hN : σ ≤ N * (r / 2)) (hstart : R 0 x y)
    (hmono : ∀ n p q, R n p q → R (n+1) p q)
    (hstep :
    ∀ n < N, ∀ p ∈ T, ∀ q ∈ T,
      intrinsicEDist T x p ≤ ENNReal.ofReal ((1 - ξ) * σ) →
      R n p q →
      tubePathLift T p q r L (R (n+1)) ∧
      tubePathLift T q p r L (fun z w => R (n+1) w z)) :
    tubeBandPaths T x y σ ξ L (R N) := by
  have h₁ : (1 - ξ) * σ ≤ σ := mul_le_of_le_one_left hσ.le (by linarith only [hξ])
  have h₂ : (1 - 2 * ξ) * σ ≤ (1 - ξ) * σ :=
    mul_le_mul_of_nonneg_right (by linarith only [hξ]) hσ.le
  constructor
  · intro s hs γ hγ hT hl
    refine tube_path_chain hr hy hstart hmono hs.1 (hs.2.trans (h₁.trans hN)) γ hγ hT hl ?_
    intro n hn p hp q hq hdist _ hpair
    exact (hstep n hn p hp q hq (hdist.trans (ENNReal.ofReal_le_ofReal hs.2)) hpair).1
  intro s hs γ hγ hT hl
  have hb : (L : ℝ) * s ≤ (1 - ξ) * σ := by
    have hh := mul_le_mul_of_nonneg_left (hs.2.trans (h₂.trans h₁)) hξ.le
    linarith only [hh,hs.2,mul_le_mul_of_nonneg_right hL hs.1]
  refine tube_path_chain (R := fun n p q => R n q p) hr hx hstart
    (fun n p q => hmono n q p) hs.1 (hs.2.trans (h₂.trans (h₁.trans hN))) γ hγ hT hl ?_
  intro n hn q hq p hp _ hdist hpair
  exact (hstep n hn p hp q hq (hdist.trans (ENNReal.ofReal_le_ofReal hb)) hpair).2

end RemovableSingularityLean.OneSidedCurvature
