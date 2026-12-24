/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An integrable comparison density for moving entries

For the edge sums we factor the band kernel through a strictly
positive density whose logarithm is `1/2`-Lipschitz. Its total
integral is four. The remaining factor is bounded and Lipschitz
uniformly in the bandwidth and center.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {L J C a b : ℝ} {k : ℝ → ℝ}

/-- Comparison density in logarithmic mass coordinates. -/
@[expose] noncomputable def edgeProfile (L J v : ℝ) : ℝ :=
  exp (-|(v - L) / (2 * J)|) / J

theorem edgeProfile_pos (hJ : 0 < J) (L v : ℝ) : 0 < edgeProfile L J v :=
  div_pos (exp_pos _) hJ

theorem continuous_edgeProfile (L J : ℝ) : Continuous (edgeProfile L J) :=
  (((continuous_id'.sub continuous_const).div_const _).abs.neg.rexp).div_const _

theorem integral_edgeProfile (hJ : 0 < J) (L : ℝ) : (∫ v, edgeProfile L J v) = 4 := by
  let f := fun y : ℝ => exp (-|y|)
  have he : (∫ y, f y) = 2 := by
    rw [show (∫ y, f y) = 2 * ∫ y in Set.Ioi (0 : ℝ), exp (-y) from
      integral_comp_abs (f := fun z => exp (-z)), integral_exp_neg_Ioi_zero, mul_one]
  have hs : (∫ v, f ((v - L) / (2 * J))) = ∫ v, f (v / (2 * J)) := by
    simp only [sub_eq_add_neg]
    exact integral_add_right_eq_self (fun v => f (v / (2 * J))) (-L)
  change (∫ v, f ((v - L) / (2 * J)) / J) = _
  rw [integral_div, hs, Measure.integral_comp_div, he, smul_eq_mul,
    abs_of_pos (mul_pos (by norm_num) hJ)]
  field_simp
  ring

theorem integrable_edgeProfile (hJ : 0 < J) (L : ℝ) : Integrable (edgeProfile L J) := by
  by_contra h
  have he := integral_edgeProfile hJ L
  rw [integral_undef h] at he
  norm_num at he

theorem log_edgeProfile_le (hJ : 1 ≤ J) (L a b : ℝ) :
    log (edgeProfile L J b) - log (edgeProfile L J a) ≤ |b - a| / 2 := by
  have hJ' : 0 < J := zero_lt_one.trans_le hJ
  unfold edgeProfile
  rw [log_div (exp_pos _).ne' hJ'.ne', log_div (exp_pos _).ne' hJ'.ne', log_exp, log_exp]
  have h := (abs_sub_abs_le_abs_sub ((a - L) / (2 * J)) ((b - L) / (2 * J)))
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div (a - b), abs_of_pos (mul_pos (by norm_num) hJ'),
    abs_sub_comm a b] at h
  have h' := div_le_div_of_nonneg_left (abs_nonneg (b - a)) (by norm_num : (0 : ℝ) < 2)
    (show 2 ≤ 2 * J by linarith only [hJ])
  linarith only [h, h']

/-- The factor left after dividing the scaled kernel by
`edgeProfile`. The exponent is clipped outside the support. -/
@[expose] noncomputable def edgeProfileFactor (k : ℝ → ℝ) (L J v : ℝ) : ℝ :=
  k ((v - L) / J) * exp (min (|(v - L) / J| / 2) 1)

theorem edgeProfile_mul_factor (hs : Function.support k ⊆ Set.Icc (-1) 1)
    (L J v : ℝ) :
    edgeProfile L J v * edgeProfileFactor k L J v = k ((v - L) / J) / J := by
  by_cases hz : k ((v - L) / J) = 0
  · rw [edgeProfileFactor, hz, zero_mul, mul_zero, zero_div]
  have h := abs_le.mpr (hs hz)
  rw [edgeProfile, edgeProfileFactor, min_eq_left (by linarith only [h] : |(v - L) / J| / 2 ≤ 1),
    mul_comm (2 : ℝ) J, ← div_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_mul_eq_mul_div, mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]

private theorem abs_exp_sub_le_of_unit (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : |exp a - exp b| ≤ exp 1 * |a - b| := by
  have he := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := Real.exp) (C := exp 1) (fun v _ => (hasDerivAt_exp v).differentiableAt)
    (fun v hv => by
      rw [(hasDerivAt_exp v).deriv, Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.mpr hv.2) hb ha
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at he

/-- Boundedness and a Lipschitz bound uniform in `L` and `J`.
The constant depends only on the unscaled kernel. -/
theorem exists_edgeFactor_bound (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L J : ℝ, 1 ≤ J →
      (∀ a, |edgeProfileFactor k L J a| ≤ C) ∧
      ∀ a b, |edgeProfileFactor k L J a - edgeProfileFactor k L J b| ≤ C * |a - b| := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hk.continuous
  obtain ⟨B, hB⟩ := hc.deriv.exists_bound_of_continuous (hk.continuous_deriv le_rfl)
  have ha := (norm_nonneg _).trans (hA 0)
  have hb := (norm_nonneg _).trans (hB 0)
  refine ⟨A * exp 1 + B * exp 1, by positivity, ?_⟩
  intro L J hJ
  let f := fun v => (v - L) / J
  let g := fun v => min (|f v| / 2) 1
  have hg (v : ℝ) : g v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hf (x y : ℝ) : |f x - f y| ≤ |x - y| := by
    unfold f
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (zero_lt_one.trans_le hJ)]
    exact div_le_self (abs_nonneg _) hJ
  have hgg (x y : ℝ) : |g x - g y| ≤ |x - y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
      ((abs_abs_sub_abs_le_abs_sub _ _).trans (hf x y))
  have hk' (x y : ℝ) : |k (f x) - k (f y)| ≤ B * |x - y| := by
    have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le (f := k)
      (C := B) (fun z _ => hk.differentiable one_ne_zero z) (fun z _ => hB z)
      (Set.mem_univ (f y)) (Set.mem_univ (f x))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hf x y) hb)
  have he (v : ℝ) : |exp (g v)| ≤ exp 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (hg v).2
  have hk₀ (v : ℝ) : |k (f v)| ≤ A := by simpa only [Real.norm_eq_abs] using hA (f v)
  constructor
  · intro x
    rw [edgeProfileFactor, abs_mul]
    exact (mul_le_mul (hk₀ x) (he x) (abs_nonneg _) ha).trans
      (le_add_of_nonneg_right (mul_nonneg hb (exp_pos _).le))
  intro x y
  have hh := (abs_exp_sub_le_of_unit (hg x) (hg y)).trans
    (mul_le_mul_of_nonneg_left (hgg x y) (exp_pos _).le)
  change |k (f x) * exp (g x) - k (f y) * exp (g y)| ≤ _
  refine (abs_sub_le _ (k (f x) * exp (g y)) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (hk₀ x) hh (abs_nonneg _) ha)
    (mul_le_mul (hk' x y) (he y) (abs_nonneg _) (mul_nonneg hb (abs_nonneg _)))).trans_eq
      (by ring)

end RemovableSingularityLean.OrderedLine
