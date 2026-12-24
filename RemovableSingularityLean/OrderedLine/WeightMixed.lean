/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightCommutator
public import RemovableSingularityLean.OrderedLine.OscEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted edge estimate

Appendix. We apply the unweighted
operator estimate to the field multiplied by the square root of the
actual weight. The commutator is controlled by the previously proved
second moment and the assumption that the input is bounded by one.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {θmin c C₀ C₁ : ℝ}

/-- Coefficient of `c` in the weighted norm estimate. -/
@[expose] noncomputable def edgeWeightConstant (J θmin : ℝ) : ℝ :=
  2 * nearbyConstant J (radiusFactor J θmin) * √(lossSquareConstant J θmin)

theorem lossSquareConstant_pos (J : ℝ) (hmin : 0 < θmin) : 0 < lossSquareConstant J θmin := by
  have hh := scaleConstant_pos hmin
  unfold lossSquareConstant radiusMomentConstant
  positivity

theorem atom_sqrt_sum_sq_triangle (hm : ∀ z ∈ s, 0 < m z) (F G : ℝ → ℝ) :
    √(∑ x ∈ s, m x * F x ^ 2) ≤ √(∑ x ∈ s, m x * G x ^ 2) +
      √(∑ x ∈ s, m x * (F x - G x) ^ 2) := by
  let H := fun x => F x - G x
  have hn (A : ℝ → ℝ) : 0 ≤ ∑ x ∈ s, m x * A x ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)
  have he (A : ℝ → ℝ) :
      ∑ x ∈ s, (√(m x) * A x) ^ 2 = ∑ x ∈ s, m x * A x ^ 2 :=
    sum_congr rfl fun x hx => by rw [mul_pow, sq_sqrt (hm x hx).le]
  have hc := sum_mul_le_sqrt_mul_sqrt s (fun x => √(m x) * G x) (fun x => √(m x) * H x)
  rw [he G, he H] at hc
  change _ ≤ √(∑ x ∈ s, m x * G x ^ 2) + √(∑ x ∈ s, m x * H x ^ 2)
  rw [sqrt_le_left (by positivity), add_sq, sq_sqrt (hn G), sq_sqrt (hn H), mul_assoc]
  refine le_trans ?_ (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hc zero_le_two) _) _)
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x hx => le_of_eq ?_
  unfold H
  have hh := sq_sqrt (hm x hx).le
  linarith only [congrArg (fun u => u * G x * (F x - G x)) hh]

variable (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
variable (hmin : 0 < θmin) (hlo : θmin ≤ θ)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1)
    (hYm : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y))

include hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hmin hlo hY hYm in
theorem norm_edgeAverage_weight_difference {Z : ℝ → E} (hZ : ∀ z ∈ s, ‖Z z‖ ≤ 1) :
    let V := atomWeight hm hθ hT hk hs (c / 2)
    let W := atomWeight hm hθ hT hk hs c
    √(∑ x ∈ s, m x * (V x * edgeAverage s m k θ T Y Z x -
      edgeAverage s m k θ T Y (fun z => V z • Z z) x) ^ 2) ≤
      edgeWeightConstant J θmin * c * √(∑ x ∈ s, m x * W x) := by
  intro V W
  let D := radiusFactor J θmin
  let C := 2 * nearbyConstant J D * c
  let R := symmetricRadius s m θ L
  let A := fun x => V x * edgeAverage s m k θ T Y Z x -
    edgeAverage s m k θ T Y (fun z => V z • Z z) x
  have hD : 0 ≤ D := zero_le_one.trans (one_le_radiusFactor hJ hmin)
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg zero_le_two (nearbyConstant_nonneg hJ hD)) hc
  have hh : (∑ x ∈ s, m x * A x ^ 2) ≤
      C ^ 2 * (lossSquareConstant J θmin * ∑ x ∈ s, m x * W x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_sq_radiusLoss_le hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hmin hlo) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have he : |A x| ≤ C * V x * (1 + radiusLoss s hne R θ x) := by
      have hh := edgeAverage_weight_difference hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hmin hlo
        hx (hYm x hx) (hY x hx) hZ
      refine hh.trans_eq ?_
      unfold C V D R
      ring
    have h := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, mul_pow, mul_pow, show V x ^ 2 = W x from
      atomWeight_half_sq hm hθ hT hk hs c x] at h
    refine (mul_le_mul_of_nonneg_left h (hm x hx).le).trans_eq ?_
    unfold W R
    ring
  refine (sqrt_le_sqrt hh).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _), sqrt_sq hC, sqrt_mul (lossSquareConstant_pos J hmin).le]
  unfold C D edgeWeightConstant
  ring

section Mixed

variable (hk' : ContDiff ℝ 1 k) (hK : ∀ v, k v ≤ C₀ / J)
    (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J) (hJ' : 1 ≤ J) (hC : 0 ≤ C₁)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) → ∀ u,
      ‖Y u x y - Y u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)|)

include hne hθ' hp hone hc hc' hmin hlo hY hYm hK hder hJ' hC hLip in
/-- The mixed estimate `l:mixed` of Theorem `l:main`, for the
crossing weight and the original edge operator. -/
theorem norm_edgeAverage_weighted {Z : ℝ → E} (hZ : ∀ z ∈ s, ‖Z z‖ ≤ 1) :
    let W := atomWeight hm hθ hT hk'.continuous hs c
    √(∑ x ∈ s, m x * W x * edgeAverage s m k θ T Y Z x ^ 2) ≤
      (edgeNormConstant C₀ C₁ θmin * J ^ (-(1 / 3 : ℝ)) + edgeWeightConstant J θmin * c) *
        √(∑ x ∈ s, m x * W x) := by
  intro W
  let V := atomWeight hm hθ hT hk'.continuous hs (c / 2)
  let U := fun z => V z • Z z
  let F := fun x => V x * edgeAverage s m k θ T Y Z x
  let G := edgeAverage s m k θ T Y U
  have he (x : ℝ) : V x ^ 2 = W x := atomWeight_half_sq hm hθ hT hk'.continuous hs c x
  have hs' : (∑ x ∈ s, m x * W x * edgeAverage s m k θ T Y Z x ^ 2) =
      ∑ x ∈ s, m x * F x ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    unfold F
    rw [mul_pow, he, mul_assoc]
  have hu : (∑ x ∈ s, m x * ‖U x‖ ^ 2) ≤ ∑ x ∈ s, m x * W x := by
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hm x hx).le
    unfold U
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ V x from (exp_pos _).le), mul_pow, he]
    exact mul_le_of_le_one_right (exp_pos _).le (by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hZ x hx) 2)
  rw [hs', add_mul]
  refine (atom_sqrt_sum_sq_triangle hm F G).trans (add_le_add ?_ ?_)
  · have hj : 0 < J := zero_lt_one.trans_le hJ'
    refine (norm_edgeAverage_unweighted hm hk' hs hp hone hK hder hJ' hC hmin hlo hT Y hY hLip
      hYm U).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) ?_)
    unfold edgeNormConstant
    positivity
  · exact norm_edgeAverage_weight_difference hm hne hθ hθ' hT hk'.continuous hs hp hone
      (zero_le_one.trans hJ') hc hc' hmin hlo Y hY hYm hZ

end Mixed

end RemovableSingularityLean.OrderedLine
