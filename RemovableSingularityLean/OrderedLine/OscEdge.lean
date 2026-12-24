/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.OscEstimate
public import RemovableSingularityLean.OrderedLine.EdgeSquareFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unweighted estimate for the edge operator

This proves `l:raw` (Appendix). We use `l:osc` on
the actual mass-step function and on the reflected data. The constant
is independent of the number and sizes of the atoms, the truncation,
the shift, the dimension and the width `J`.
-/

public section

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ θmin C₀ C₁ : ℝ}

open Finset

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem memLp_two_massStep (hm : ∀ z ∈ s, 0 < m z) (Z : ℝ → E) :
    MemLp (massStep s m Z) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (integrable_massStep s m Z).aestronglyMeasurable).mpr
  simp only [massStep_norm_sq hm Z]
  exact integrable_massStep _ _ _

theorem edgeControl_le (hm : ∀ z ∈ s, 0 < m z) (Z : ℝ → E) :
    edgeControl s m Z ≤ ENNReal.ofReal (7696 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2) := by
  have he := tsum_sq_dyadicOsc_le (memLp_two_massStep hm Z)
  rw [integral_massStep_norm_sq hm Z] at he
  have hn : 0 ≤ ∑ x ∈ s, m x * ‖Z x‖ ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)
  unfold edgeControl
  refine (add_le_add_right (mul_le_mul_right he 2) _).trans_eq ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem edgeFactor_le_rpow (hC : 0 ≤ C₀) (hJ : 1 ≤ J) (B : ℝ) :
    edgeFactor (C₀ / J) B ≤ edgeFactor C₀ B * (J ^ (-(1 / 3 : ℝ))) ^ 2 := by
  have hj : 0 < J := by linarith only [hJ]
  have h : J⁻¹ ≤ (J ^ (-(1 / 3 : ℝ))) ^ 2 := by
    rw [← Real.rpow_mul_natCast hj.le]
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hJ
      (show (-1 : ℝ) ≤ -(1 / 3) * ((2 : ℕ) : ℝ) by norm_num)
  have he : (6 * (C₀ / J) * B ^ 2) ^ (1 / 3 : ℝ) =
      (6 * C₀ * B ^ 2) ^ (1 / 3 : ℝ) * J ^ (-(1 / 3 : ℝ)) := by
    rw [show 6 * (C₀ / J) * B ^ 2 = 6 * C₀ * B ^ 2 / J by ring,
      Real.div_rpow (by positivity) hj.le, Real.rpow_neg hj.le, div_eq_mul_inv]
  rw [edgeFactor, edgeFactor, he, mul_pow, add_mul, ← mul_assoc,
    div_eq_mul_inv C₀ J, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

/-- The constant in `l:raw` depends only on the kernel and field
bounds and the lower bound on the exponent. -/
@[expose] noncomputable def edgeNormConstant (C₀ C₁ θmin : ℝ) : ℝ :=
  √(30784 * edgeFactor C₀ (costBound C₀ C₁ θmin))

private theorem edgeControl_pair_le (hm : ∀ z ∈ s, 0 < m z) (Z : ℝ → E) :
    edgeControl s m Z + edgeControl (s.image Neg.neg) (fun z => m (-z)) (fun z => Z (-z)) ≤
      ENNReal.ofReal (15392 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2) := by
  have hm' : ∀ z ∈ s.image Neg.neg, 0 < m (-z) := by
    intro z hz
    obtain ⟨z, hzs, rfl⟩ := mem_image.mp hz
    simpa only [neg_neg] using hm z hzs
  have he := edgeControl_le (m := fun z => m (-z)) hm' (fun z => Z (-z))
  simp only [sum_image neg_injective.injOn, neg_neg] at he
  have hn : 0 ≤ ∑ x ∈ s, m x * ‖Z x‖ ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)
  refine (add_le_add (edgeControl_le hm Z) he).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

variable (hm : ∀ z ∈ s, 0 < m z) (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) (hK : ∀ v, k v ≤ C₀ / J)
    (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J) (hJ : 1 ≤ J) (hC : 0 ≤ C₁)
    (hθ : 0 < θmin) (hmin : θmin ≤ θ) {T : WithTop ℝ} (hT : 0 < T)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) → ∀ u,
      ‖Y u x y - Y u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)|)
    (hYm : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y))

include hm hk hs hp hone hK hder hJ hC hθ hmin hT hY hLip hYm

/-- The nonasymptotic squared estimate before combining the powers of `J`. -/
theorem sum_sq_edgeAverage_unweighted (Z : ℝ → E) :
    (∑ x ∈ s, m x * edgeAverage s m k θ T Y Z x ^ 2) ≤
      30784 * edgeFactor (C₀ / J) (costBound C₀ C₁ θmin) * ∑ x ∈ s, m x * ‖Z x‖ ^ 2 := by
  have he := sum_sq_edgeAverage_le hm hk hs hp hone hK hder hJ hC hθ hmin hT Y hY hLip hYm Z
  have hn : 0 ≤ ∑ x ∈ s, m x * ‖Z x‖ ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)
  have hc := edgeFactor_nonneg ((hp 0).trans (hK 0)) (costBound C₀ C₁ θmin)
  have h := he.trans (mul_le_mul_right (edgeControl_pair_le hm Z) _)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h.trans_eq (by ring)

/-- The unweighted estimate `l:raw` for the actual edge average and
arbitrary vector data, with finite or infinite truncation. -/
theorem norm_edgeAverage_unweighted (Z : ℝ → E) :
    √(∑ x ∈ s, m x * edgeAverage s m k θ T Y Z x ^ 2) ≤
      edgeNormConstant C₀ C₁ θmin * J ^ (-(1 / 3 : ℝ)) * √(∑ x ∈ s, m x * ‖Z x‖ ^ 2) := by
  have hj : 0 < J := by linarith only [hJ]
  have hc : 0 ≤ C₀ := by
    simpa only [zero_mul] using (le_div_iff₀ hj).mp ((hp 0).trans (hK 0))
  have hn : 0 ≤ ∑ x ∈ s, m x * ‖Z x‖ ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)
  have he := sum_sq_edgeAverage_unweighted hm hk hs hp hone hK hder hJ hC hθ hmin hT
    Y hY hLip hYm Z
  have hh := he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (edgeFactor_le_rpow hc hJ (costBound C₀ C₁ θmin)) (by norm_num)) hn)
  refine (Real.sqrt_le_sqrt hh).trans_eq ?_
  have hb := edgeFactor_nonneg hc (costBound C₀ C₁ θmin)
  rw [← mul_assoc (30784 : ℝ), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  rfl

end RemovableSingularityLean.OrderedLine
