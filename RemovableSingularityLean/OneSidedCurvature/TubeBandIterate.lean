/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubePathBoth
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagating the allowed separation through a finite chain

§6. The factor 1 + 6C covers the normal separation from
the next chart as well as all previous bounds. The speed factor
remains unchanged under concatenation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set
open scoped ENNReal NNReal

private theorem tube_step_mono {T : Set E3} {p q : E3} {a b : ℝ} (hab : a ≤ b)
    (h : tubeNormalStep T a p q) : tubeNormalStep T b p q := by
  obtain ⟨n,hn,t,ht,hq⟩ := h
  exact ⟨n,hn,t,⟨ht.1,ht.2.trans hab⟩,hq⟩

private theorem tube_lift_mono {T : Set E3} {x y : E3} {L : ℝ≥0} {r : ℝ}
    {P Q : E3 → E3 → Prop} (h : tubePathLift T x y r L P) (hPQ : ∀ p q, P p q → Q p q) :
    tubePathLift T x y r L Q := by
  intro s hs hs' γ hγ hT hl
  obtain ⟨η,hη,hm,hk,hrel⟩ := h hs hs' γ hγ hT hl
  exact ⟨η,hη,hm,hk,fun t ht => hPQ _ _ (hrel t ht)⟩

theorem tube_band_iterate {T : Set E3} {x y : E3} {L : ℝ≥0} {σ ξ d C τ : ℝ} {m : ℕ}
    (hσ : 0 < σ) (hξ : 0 < ξ) (hd : 0 < d) (hC : 0 < C) (hτ : 0 < τ)
    (hL : (L : ℝ) ≤ 1 + ξ) (hx : x ∈ T) (hy : y ∈ T)
    (hm : 16 / (ξ * d) ≤ m) :
    let A := 1 + 6 * C
    let ρ := ξ * σ
    tubeNormalStep T (ρ * τ) x y →
    (∀ n < m, ∀ p ∈ T, ∀ q ∈ T,
      intrinsicEDist T x p ≤ ENNReal.ofReal ((1 - ξ) * σ) →
      tubeNormalStep T (ρ * (A ^ n * τ)) p q →
      let K := 6 * (ρ * (C * (A ^ n * τ)))
      tubePathLift T p q (ρ * d / 8) L (tubeNormalStep T K) ∧
      tubePathLift T q p (ρ * d / 8) L (fun z w => tubeNormalStep T K w z)) →
    tubeBandPaths T x y σ ξ L (tubeNormalStep T (ρ * (A ^ m * τ))) := by
  intro A ρ hstart hstep
  have hρ := mul_pos hξ hσ
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA' := zero_lt_one.trans_le hA
  have hN : σ ≤ (m : ℝ) * (ρ * d / 8 / 2) := by
    have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hξ hd)).mp hm) hσ.le
    unfold ρ
    linarith only [H]
  let R := fun n : ℕ => tubeNormalStep T (ρ * (A ^ n * τ))
  refine tube_path_both (R := R) hσ hξ (div_pos (mul_pos hρ hd) (by norm_num)) hL
    hx hy hN ?_ ?_ ?_
  · simpa only [R,pow_zero,one_mul] using hstart
  · intro n p q h
    exact tube_step_mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hA (Nat.le_succ n)) hτ.le) hρ.le) h
  intro n hn p hp q hq hdist hpair
  obtain ⟨hf,hr⟩ := hstep n hn p hp q hq hdist hpair
  have hbound : 6 * (ρ * (C * (A ^ n * τ))) ≤ ρ * (A ^ (n + 1) * τ) := by
    rw [pow_succ]
    have hpos : 0 ≤ ρ * (A ^ n * τ) := mul_nonneg hρ.le (by positivity)
    have hcoef : 6 * C ≤ A := le_add_of_nonneg_left zero_le_one
    linarith only [mul_le_mul_of_nonneg_right hcoef hpos]
  exact ⟨tube_lift_mono hf (fun _ _ => tube_step_mono hbound),
    tube_lift_mono (T := T) (x := q) (y := p) (L := L) (r := ρ * d / 8)
      (P := fun z w => tubeNormalStep T (6 * (ρ * (C * (A ^ n * τ)))) w z)
      (Q := fun z w => R (n+1) w z) hr (fun _ _ => tube_step_mono hbound)⟩

end RemovableSingularityLean.OneSidedCurvature
