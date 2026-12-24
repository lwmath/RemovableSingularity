/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightMixed
public import RemovableSingularityLean.OrderedLine.WeightInteriorColumn
public import RemovableSingularityLean.OrderedLine.WeightInteriorMatrix
public import RemovableSingularityLean.OrderedLine.QuadraticEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Weighted interior estimate

Theorem `l:main`, estimate `l:op` (Appendix). We combine Jensen's inequality for each row and the
weighted column estimate. This proves the conjugation bound directly
in the finite measure on the atoms. The original quadratic estimate
then gives the claimed coefficient for the identity minus `c H`.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {θmin c C₀ : ℝ}

variable (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
variable (hmin : 0 < θmin) (hlo : θmin ≤ θ) (hK : ∀ v, k v ≤ C₀ / J)

include hne hθ' hp hone hJ hc hc' hmin hlo hK in
/-- Commutator bound, squared, in the unweighted norm. The input field
is multiplied by the square root of the weight on the right. -/
theorem sum_sq_interiorAverage_weight_difference (Z : ℝ → E) :
    let V := atomWeight hm hθ hT hk hs (c / 2)
    let W := atomWeight hm hθ hT hk hs c
    (∑ x ∈ s, m x * ‖V x • interiorAverage s m k θ T Z x -
      interiorAverage s m k θ T (fun y => V y • Z y) x‖ ^ 2) ≤
      interiorColumnConstant C₀ J θmin * c ^ 2 * ∑ y ∈ s, m y * W y * ‖Z y‖ ^ 2 := by
  intro V W
  let A := interiorMatrix s m k θ T
  calc
    _ ≤ ∑ x ∈ s, m x * ∑ y ∈ s, A x y * (V x - V y) ^ 2 * ‖Z y‖ ^ 2 :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (interiorAverage_sub_sq_le hm hx hθ hT hk hs hp hone Z V) (hm x hx).le
    _ = ∑ y ∈ s, (∑ x ∈ s, m x * (A x y * (V x - V y) ^ 2)) * ‖Z y‖ ^ 2 := by
      simp only [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun y hy => ?_
      rw [← mul_assoc (interiorColumnConstant _ _ _ * c ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (interiorMatrix_weighted_column hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hmin hlo hK hy)
        (sq_nonneg _)

include hne hθ' hp hone hJ hc hc' hmin hlo hK in
theorem norm_interiorAverage_weight_difference (Z : ℝ → E) :
    let V := atomWeight hm hθ hT hk hs (c / 2)
    let W := atomWeight hm hθ hT hk hs c
    √(∑ x ∈ s, m x * ‖V x • interiorAverage s m k θ T Z x -
      interiorAverage s m k θ T (fun y => V y • Z y) x‖ ^ 2) ≤
      √(interiorColumnConstant C₀ J θmin) * c * √(∑ y ∈ s, m y * W y * ‖Z y‖ ^ 2) := by
  intro V W
  have hh := sum_sq_interiorAverage_weight_difference hm hne hθ hθ' hT hk hs hp hone hJ hc hc'
    hmin hlo hK Z
  have hn : 0 ≤ interiorColumnConstant C₀ J θmin :=
    mul_nonneg (interiorEntryConstant_nonneg ((hp 0).trans (hK 0)) _)
      (mul_nonneg (scaleConstant_pos hmin).le (add_nonneg (exp_pos _).le zero_le_one))
  refine (sqrt_le_sqrt hh).trans_eq ?_
  rw [sqrt_mul (mul_nonneg hn (sq_nonneg _)), sqrt_mul hn, sqrt_sq hc]

omit [CompleteSpace E] in
private theorem weighted_residual_triangle (hm : ∀ z ∈ s, 0 < m z) (U H G : ℝ → E)
    (hc : 0 ≤ c) :
    √(∑ x ∈ s, m x * ‖U x - c • H x‖ ^ 2) ≤
      √(∑ x ∈ s, m x * ‖U x - c • G x‖ ^ 2) +
      c * √(∑ x ∈ s, m x * ‖H x - G x‖ ^ 2) := by
  have h := atom_sqrt_sum_sq_triangle hm (fun x => ‖U x - c • H x‖) (fun x => ‖U x - c • G x‖)
  refine h.trans (add_le_add_right ?_ _)
  rw [show c * √(∑ x ∈ s, m x * ‖H x - G x‖ ^ 2) =
    √(c ^ 2 * ∑ x ∈ s, m x * ‖H x - G x‖ ^ 2) by rw [sqrt_mul (sq_nonneg _), sqrt_sq hc], mul_sum]
  refine sqrt_le_sqrt (sum_le_sum fun x hx => ?_)
  rw [mul_left_comm (c ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (hm x hx).le
  have he := abs_norm_sub_norm_le (U x - c • H x) (U x - c • G x)
  rw [show U x - c • H x - (U x - c • G x) = -(c • (H x - G x)) by module,
    norm_neg, norm_smul, Real.norm_of_nonneg hc] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs, mul_pow] at hh
  exact hh

variable (hk' : ContDiff ℝ 1 k) (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J)

include hne hθ' hp hone hJ hc hc' hmin hlo hK hder in
/-- The weighted operator estimate `l:op` for every field. The
coefficient of `c / J` is independent of `J`, while the coefficient
of `c²` may depend on `J` as well. -/
theorem norm_sub_smul_interiorAverage_weighted (Z : ℝ → E) :
    let W := atomWeight hm hθ hT hk'.continuous hs c
    √(∑ x ∈ s, m x * W x * ‖Z x - c • interiorAverage s m k θ T Z x‖ ^ 2) ≤
      (1 + 4 * (C₀ / J) * c + (8 + √(interiorColumnConstant C₀ J θmin)) * c ^ 2) *
        √(∑ x ∈ s, m x * W x * ‖Z x‖ ^ 2) := by
  intro W
  let V := atomWeight hm hθ hT hk'.continuous hs (c / 2)
  let U := fun x => V x • Z x
  let H := fun x => V x • interiorAverage s m k θ T Z x
  let G := interiorAverage s m k θ T U
  have he (x : ℝ) (z : E) : m x * W x * ‖z‖ ^ 2 = m x * ‖V x • z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ V x from (exp_pos _).le), mul_pow,
      show V x ^ 2 = W x from atomWeight_half_sq hm hθ hT hk'.continuous hs c x, mul_assoc]
  have hi : (∑ x ∈ s, m x * W x * ‖Z x - c • interiorAverage s m k θ T Z x‖ ^ 2) =
      ∑ x ∈ s, m x * ‖U x - c • H x‖ ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [he, smul_sub, smul_comm (V x) c]
  have hz : (∑ x ∈ s, m x * W x * ‖Z x‖ ^ 2) = ∑ x ∈ s, m x * ‖U x‖ ^ 2 :=
    sum_congr rfl fun x _ => he x (Z x)
  have hc₀ := (hp 0).trans (hK 0)
  have ha : 0 ≤ 1 + 4 * (C₀ / J) * c + 8 * c ^ 2 := by positivity
  have hu := sqrt_le_sqrt (sum_sq_sub_smul_interiorAverage_le hm hθ hT hk' hs hp hone hder hθ' U hc)
  rw [sqrt_mul (sq_nonneg _), sqrt_sq ha, ← hz] at hu
  have hd := norm_interiorAverage_weight_difference hm hne hθ hθ' hT hk'.continuous hs hp hone
    hJ hc hc' hmin hlo hK Z
  rw [hi]
  refine (weighted_residual_triangle hm U H G hc).trans
    ((add_le_add hu (mul_le_mul_of_nonneg_left hd hc)).trans_eq ?_)
  unfold W
  ring

end RemovableSingularityLean.OrderedLine
