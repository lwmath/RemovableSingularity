/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exceptional centers and the second moment of radius loss

Appendix. The comparison point may be anywhere on
the line. A ball about it contains an atom whose radius is at most
twice as large. The exponential moment then yields the claimed tail
estimate for the actual crossing weights, and a second moment for
the logarithmic factor in the edge commutator.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}
open scoped Classical

variable {θmin c D Λ : ℝ}

/-- The exceptional set in `l:exception`. The finite or infinite
cutoff condition is written as `R x / D ≤ T`. -/
@[expose] noncomputable def exceptionalCenters (R : ℝ → ℝ) (T : WithTop ℝ) (D Λ : ℝ) : Set ℝ :=
  {x | ((R x / D : ℝ) : WithTop ℝ) ≤ T ∧ ∃ y, |x - y| ≤ D * R x ∧ R y < R x / Λ}

variable (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)

include hm hne hθ in
theorem exists_atom_near_radius (L y : ℝ) :
    ∃ z ∈ s, |y - z| ≤ symmetricRadius s m θ L y := by
  by_contra! h
  have he : symmetricMass s m y (symmetricRadius s m θ L y) = 0 := by
    unfold symmetricMass
    exact sum_eq_zero fun z hz => False.elim
      ((h z (mem_filter.mp hz).1).not_ge (mem_filter.mp hz).2)
  have hh := (symmetricRadius_isLeast hm hne hθ L y).1.2
  rw [he, zero_mul] at hh
  exact (exp_pos _).not_ge hh

include hm hne hθ hθ' in
theorem exceptional_loss (hΛ : 1 ≤ Λ)
    (hx : x ∈ exceptionalCenters (symmetricRadius s m θ L) T D Λ) :
    θ * log Λ ≤ radiusLoss s hne (symmetricRadius s m θ L) θ x + (D + 1 + log 2) := by
  let R := symmetricRadius s m θ L
  have hR (a : ℝ) : 0 < R a := symmetricRadius_pos hm hne hθ L a
  obtain ⟨_, y, hxy, hy⟩ := hx
  obtain ⟨z, hz, hz'⟩ := exists_atom_near_radius hm hne hθ L y
  have hr : R z ≤ 2 * R y := by
    have hh := (abs_sub_le_iff.mp (symmetricRadius_lipschitz hm hne hθ L y z)).2
    unfold R
    linarith only [hh, hz']
  have hl : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hy' : R y ≤ R x := hy.le.trans (div_le_self (hR x).le hΛ)
  have hd : |x - z| / R x ≤ D + 1 := by
    rw [div_le_iff₀ (hR x), add_mul, one_mul]
    exact (abs_sub_le x y z).trans (add_le_add hxy (hz'.trans hy'))
  have ha := log_le_log (hR z) hr
  have hb := log_le_log (hR y) hy.le
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (hR y).ne'] at ha
  change log (R y) ≤ log (R x / Λ) at hb
  rw [log_div (hR x).ne' hl.ne'] at hb
  have hlog := le_radiusLoss hne R θ x hz
  change θ * log Λ ≤ radiusLoss s hne R θ x + _
  linarith only [mul_le_mul_of_nonneg_left ha hθ.le, mul_le_mul_of_nonneg_left hb hθ.le,
    hlog, hd, mul_le_of_le_one_left (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hθ']

include hne hθ' hp hone hJ hc hc' in
/-- The weighted exceptional-center bound `l:exception` with a
constant depending only on `D`, `J` and the lower exponent bound.
The proof gives the estimate for every `Λ ≥ 1`. -/
theorem sum_exceptionalCenters_le (hmin : 0 < θmin) (hlo : θmin ≤ θ)
    (D : ℝ) (hΛ : 1 ≤ Λ) :
    let R := symmetricRadius s m θ L
    let W := atomWeight hm hθ hT hk hs c
    let A := s.filter (fun x => x ∈ exceptionalCenters R T D Λ)
    (∑ x ∈ A, m x * W x) ≤
      exp ((D + 1 + log 2) / 4) * radiusMomentConstant J θmin * Λ ^ (-(θ / 4)) *
        ∑ x ∈ s, m x * W x := by
  classical
  intro R W A
  let F := fun x => exp (radiusLoss s hne R θ x / 4)
  let C := exp ((D + 1 + log 2) / 4) * Λ ^ (-(θ / 4))
  have hl := lt_of_lt_of_le zero_lt_one hΛ
  have hC : 0 ≤ C := mul_nonneg (exp_pos _).le (rpow_nonneg hl.le _)
  have hn (x : ℝ) (hx : x ∈ s) : 0 ≤ m x * W x := mul_nonneg (hm x hx).le (exp_pos _).le
  have h := sum_exp_radiusLoss_le hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hmin hlo
  calc
    _ ≤ C * ∑ x ∈ A, m x * W x * F x := by
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [mul_left_comm]
      refine le_mul_of_one_le_right (hn x (mem_filter.mp hx).1) ?_
      unfold C F
      rw [rpow_def_of_pos hl, ← exp_add, ← exp_add, one_le_exp_iff]
      have hh := exceptional_loss hm hne hθ hθ' hΛ (mem_filter.mp hx).2
      unfold R
      linarith only [hh]
    _ ≤ C * ∑ x ∈ s, m x * W x * F x := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) hC
      exact fun x hx _ => mul_nonneg (hn x hx) (exp_pos _).le
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left h hC).trans_eq ?_
      unfold C W
      ring

/-- Uniform second moment constant for the logarithmic loss. -/
@[expose] noncomputable def lossSquareConstant (J θmin : ℝ) : ℝ :=
  32 * exp (1 / 4) * radiusMomentConstant J θmin

include hne hθ' hp hone hJ hc hc' in
theorem sum_sq_radiusLoss_le (hmin : 0 < θmin) (hlo : θmin ≤ θ) :
    let R := symmetricRadius s m θ L
    let W := atomWeight hm hθ hT hk hs c
    (∑ x ∈ s, m x * W x * (1 + radiusLoss s hne R θ x) ^ 2) ≤
      lossSquareConstant J θmin * ∑ x ∈ s, m x * W x := by
  intro R W
  have h := sum_exp_radiusLoss_le hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hmin hlo
  rw [lossSquareConstant, mul_assoc (32 * exp (1 / 4))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm (32 * exp (1 / 4))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hm x hx).le (exp_pos _).le)
  let p := radiusLoss s hne R θ x
  have hp : 0 ≤ p := radiusLoss_nonneg hne R θ hx
  have hs := pow_div_factorial_le_exp ((1 + p) / 4) (by positivity) 2
  rw [show (1 + p) / 4 = 1 / 4 + p / 4 by ring, exp_add] at hs
  norm_num [Nat.factorial] at hs
  change (1 + p) ^ 2 ≤ 32 * exp (1 / 4) * exp (p / 4)
  linarith only [hs]

end RemovableSingularityLean.OrderedLine
