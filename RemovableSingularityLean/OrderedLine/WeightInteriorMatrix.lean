/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightInteriorKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix representation and row estimate for the interior average

The original iterated integrals are represented by a finite positive
matrix, with row sums at most one by the continuous and jump mass
identity. This gives Jensen's inequality for each row.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hθ : 0 < θ)
    (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)

omit [CompleteSpace E] in
private theorem integrand_matrix_sum (Z : ℝ → E) (u : Bias) (ht : 0 ≤ t) :
    (∑ y ∈ s, interiorIntegrand s m k θ (fun z => if y = z then (1 : ℝ) else 0)
      x u t • Z y) = interiorIntegrand s m k θ Z x u t := by
  let a := k (-log (intervalMass s m x u t * t ^ θ)) / (intervalMass s m x u t * t)
  calc
    _ = ∑ y ∈ s, if entryTime x y u ≤ t then (a * m y) • Z y else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [interiorIntegrand_single _ _ _ _ _ hy _ ht, ite_smul, zero_smul]
    _ = _ := by
      rw [← sum_filter]
      simp only [entryTime_le_iff _ _ _ ht, interiorIntegrand, a, smul_sum, smul_smul]

include hm hx hθ hk hs in
theorem interiorAverage_matrix (Z : ℝ → E) (T : WithTop ℝ) :
    interiorAverage s m k θ T Z x = ∑ y ∈ s, interiorMatrix s m k θ T x y • Z y := by
  let f (y : ℝ) := interiorIntegrand s m k θ (fun z => if y = z then (1 : ℝ) else 0) x
  let g (y : ℝ) (u : Bias) := (∫ t in lengthRange T, f y u t)
  have hi (y : ℝ) := integrable_interiorIntegrand hm hx hθ hk hs
    (fun z => if y = z then (1 : ℝ) else 0) T
  have hu (y : ℝ) : Integrable (g y) biasMeasure := (hi y).1.integral_prod_left
  have he (y : ℝ) : interiorMatrix s m k θ T x y • Z y =
      θ • ∫ u, g y u • Z y ∂biasMeasure := by
    rw [integral_smul_const, smul_smul]
    rfl
  change θ • (∫ u, ∫ t in lengthRange T, interiorIntegrand s m k θ Z x u t
    ∂volume ∂biasMeasure) = _
  simp_rw [he]
  rw [← smul_sum, ← integral_finsetSum s (fun y _ => (hu y).smul_const (Z y))]
  refine congrArg (θ • ·) (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
  dsimp only [g]
  simp_rw [← integral_smul_const]
  rw [← integral_finsetSum s (fun y _ => Integrable.smul_const ((hi y).2 u) (Z y))]
  exact setIntegral_congr_fun (measurableSet_lengthRange T) fun t ht =>
    (integrand_matrix_sum Z u ht.1.le).symm

include hm hx hθ hT hk hs hp hone in
theorem sum_interiorMatrix_le_one : ∑ y ∈ s, interiorMatrix s m k θ T x y ≤ 1 := by
  have hi := interiorAverage_one_le_one hm hx hθ hT hk hs hp hone
  rw [interiorAverage_matrix hm hx hθ hk hs] at hi
  simpa only [smul_eq_mul, mul_one] using hi

omit [CompleteSpace E] in
private theorem row_norm_sq_le (A : ℝ → ℝ) (ha : ∀ y ∈ s, 0 ≤ A y)
    (hs : ∑ y ∈ s, A y ≤ 1) (Z : ℝ → E) :
    ‖∑ y ∈ s, A y • Z y‖ ^ 2 ≤ ∑ y ∈ s, A y * ‖Z y‖ ^ 2 := by
  let a := ‖∑ y ∈ s, A y • Z y‖
  have h : a ≤ ∑ y ∈ s, A y * ‖Z y‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
    rw [norm_smul, Real.norm_of_nonneg (ha y hy)]
  have he : 2 * a * (∑ y ∈ s, A y * ‖Z y‖) ≤
      (∑ y ∈ s, A y) * a ^ 2 + ∑ y ∈ s, A y * ‖Z y‖ ^ 2 := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    linarith only [mul_nonneg (ha y hy) (sq_nonneg (a - ‖Z y‖))]
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (show 0 ≤ a from norm_nonneg _))
  change a ^ 2 ≤ _
  linarith only [hh, he, mul_le_of_le_one_left (sq_nonneg a) hs]

include hm hx hθ hT hk hs hp hone in
theorem interiorAverage_sub_sq_le (Z : ℝ → E) (V : ℝ → ℝ) :
    ‖V x • interiorAverage s m k θ T Z x -
      interiorAverage s m k θ T (fun y => V y • Z y) x‖ ^ 2 ≤
        ∑ y ∈ s, interiorMatrix s m k θ T x y * (V x - V y) ^ 2 * ‖Z y‖ ^ 2 := by
  rw [interiorAverage_matrix hm hx hθ hk hs, interiorAverage_matrix hm hx hθ hk hs,
    smul_sum, ← sum_sub_distrib]
  let A := interiorMatrix s m k θ T x
  have he (y : ℝ) :
      V x • (A y • Z y) - A y • V y • Z y = A y • (V x - V y) • Z y := by
    rw [sub_smul, smul_sub, smul_comm (V x)]
  change ‖∑ y ∈ s, (V x • (A y • Z y) - A y • V y • Z y)‖ ^ 2 ≤ _
  simp_rw [he]
  refine (row_norm_sq_le A (fun y hy => interiorMatrix_nonneg hm hx hy hθ hp T)
    (sum_interiorMatrix_le_one hm hx hθ hT hk hs hp hone)
    (fun y => (V x - V y) • Z y)).trans_eq ?_
  exact sum_congr rfl fun y _ => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]

end RemovableSingularityLean.OrderedLine
