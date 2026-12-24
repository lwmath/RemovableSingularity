/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbDrop
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changes of a kernel and of a normalized weight

The same integral of `k + |k'|` bounds both the variation of the
kernel and the change in normalized weights when old mass is lost.
The second inequality follows by differentiating
`(exp (v - b) - 1) k(v)` up to the final level `b`.
-/

public section

open MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {k : ℝ → ℝ} {a b : ℝ}

/-- The density used in the perturbation estimates. -/
@[expose] noncomputable def perturbDensity (k : ℝ → ℝ) (v : ℝ) : ℝ :=
  k v + |deriv k v|

theorem perturbDensity_nonneg (hp : ∀ v, 0 ≤ k v) (v : ℝ) : 0 ≤ perturbDensity k v :=
  add_nonneg (hp _) (abs_nonneg _)

theorem continuous_perturbDensity (hk : ContDiff ℝ 1 k) : Continuous (perturbDensity k) :=
  hk.continuous.add (hk.continuous_deriv le_rfl).abs

theorem integrable_perturbDensity (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) :
    Integrable (perturbDensity k) :=
  (hk.continuous.integrable_of_hasCompactSupport hc).add
    ((hk.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).abs

theorem integral_perturbDensity (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    (hone : ∫ v, k v = 1) :
    (∫ v, perturbDensity k v) = 1 + ∫ v, |deriv k v| := by
  unfold perturbDensity
  rw [integral_add (hk.continuous.integrable_of_hasCompactSupport hc)
    ((hk.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).abs, hone]

private theorem cumulative_perturbDensity_sub (hi : Integrable (perturbDensity k)) (hab : a ≤ b) :
    cumulative (perturbDensity k) b - cumulative (perturbDensity k) a =
      ∫ v in Set.Ioc a b, perturbDensity k v := by
  rw [cumulative, ← Set.Iic_union_Ioc_eq_Iic hab, setIntegral_union
    (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
    cumulative, add_sub_cancel_left]

theorem abs_sub_le_perturbDensity (hk : ContDiff ℝ 1 k) (hp : ∀ v, 0 ≤ k v)
    (hi : Integrable (perturbDensity k)) (hab : a ≤ b) :
    |k a - k b| ≤ cumulative (perturbDensity k) b - cumulative (perturbDensity k) a := by
  have hc := hk.continuous_deriv le_rfl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => ((hk.differentiable one_ne_zero) t).hasDerivAt) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hab] at he
  rw [abs_sub_comm, ← he, cumulative_perturbDensity_sub hi hab]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (Integrable.abs (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
    hi.integrableOn ?_)
  exact fun v => le_add_of_nonneg_left (hp v)

theorem normalized_loss_le_perturbDensity (hk : ContDiff ℝ 1 k) (hp : ∀ v, 0 ≤ k v)
    (hi : Integrable (perturbDensity k)) (hab : a ≤ b) :
    k a * (1 - exp (a - b)) ≤
      cumulative (perturbDensity k) b - cumulative (perturbDensity k) a := by
  let F := fun v => (exp (v - b) - 1) * k v
  let G := fun v => exp (v - b) * k v + (exp (v - b) - 1) * deriv k v
  have hd (v : ℝ) : HasDerivAt F (G v) v := by
    have h := ((((hasDerivAt_id' v).sub_const b).exp).sub_const 1).mul
      ((hk.differentiable one_ne_zero) v).hasDerivAt
    rw [mul_one] at h
    exact h
  have hE : Continuous (fun v => exp (v - b)) := (continuous_id'.sub continuous_const).rexp
  have hG : Continuous G :=
    (hE.mul hk.continuous).add ((hE.sub continuous_const).mul (hk.continuous_deriv le_rfl))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun v _ => hd v) (hG.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hab] at he
  rw [cumulative_perturbDensity_sub hi hab]
  calc
    _ = ∫ v in Set.Ioc a b, G v := by
      rw [he]
      simp only [F, sub_self, exp_zero]
      ring
    _ ≤ _ := by
      refine setIntegral_mono_on (hG.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hi.integrableOn measurableSet_Ioc fun v hv => ?_
      have hv' := exp_le_one_iff.mpr (sub_nonpos.mpr hv.2)
      refine add_le_add (mul_le_of_le_one_left (hp v) hv') ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith only [exp_pos (v - b)], by linarith only [hv']⟩)

end RemovableSingularityLean.OrderedLine
