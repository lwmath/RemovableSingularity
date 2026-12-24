/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.Crossing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two simultaneous entries

Appendix. The four corner values of the distribution
function give the change in either drop when a pair switches order.
We compute the signed mixed difference by two integrations, keeping
the time of entry fixed.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

variable {a b d σ : ℝ}

/-- The drop produced by adding mass `a` after mass `σ`, with
`d = t ^ θ` frozen at the entry time. -/
@[expose] noncomputable def massDrop (k : ℝ → ℝ) (d σ a : ℝ) : ℝ :=
  cumulative k (-log (σ * d)) - cumulative k (-log ((σ + a) * d))

theorem integral_entryDensity_eq_massDrop (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)
    (hy : y ∈ s) (hxy : y ≠ x) (hk : Continuous k) (hi : Integrable k)
    (θ : ℝ) (u : Bias) :
    (∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q) =
      massDrop k (entryTime x y u ^ θ) (entryMass s m x y u 0) (m y) := by
  have hp := entryMass_pos hm hx hxy u (le_refl 0)
  rw [entryMass, add_zero] at hp
  simp only [entryDensity, entryMass, add_zero, massDrop]
  exact integral_add_mass hk hi hp (rpow_pos_of_pos (entryTime_pos hxy u) _) (hm y hy).le

theorem massDrop_switch (k : ℝ → ℝ) (d σ a b : ℝ) :
    massDrop k d σ a - massDrop k d (σ + b) a =
      massDrop k d σ b - massDrop k d (σ + a) b := by
  unfold massDrop
  rw [add_right_comm σ b a]
  ring

private theorem density_integrable (hk : Continuous k) (hσ : 0 < σ) (hd : 0 < d)
    (a : ℝ) :
    IntegrableOn (fun p => k (-log ((σ + p) * d)) / (σ + p)) (Set.Ioc 0 a) := by
  have hc : ContinuousOn (fun p => k (-log ((σ + p) * d)) / (σ + p)) (Set.Icc 0 a) := by
    refine (hk.comp_continuousOn
      ((((continuous_const.add continuous_id').mul continuous_const).continuousOn.log ?_).neg)).div
      (continuous_const.add continuous_id').continuousOn ?_
    · exact fun p hp => (mul_pos (add_pos_of_pos_of_nonneg hσ hp.1) hd).ne'
    · exact fun p hp => (add_pos_of_pos_of_nonneg hσ hp.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem density_drop (hk : ContDiff ℝ 1 k) (hσ : 0 < σ) (hd : 0 < d) (hb : 0 ≤ b) :
    (∫ q in Set.Ioc 0 b,
      (k (-log ((σ + q) * d)) + deriv k (-log ((σ + q) * d))) / (σ + q) ^ 2) =
      k (-log (σ * d)) / σ - k (-log ((σ + b) * d)) / (σ + b) := by
  let f := fun q => k (-log ((σ + q) * d)) / (σ + q)
  let g := fun q => (k (-log ((σ + q) * d)) + deriv k (-log ((σ + q) * d))) / (σ + q) ^ 2
  have hp (q : ℝ) (hq : q ∈ Set.Icc 0 b) : 0 < σ + q := add_pos_of_pos_of_nonneg hσ hq.1
  have hh (q : ℝ) (hq : q ∈ Set.Icc 0 b) : HasDerivAt f (-g q) q := by
    have h := (hasDerivAt_id' q).const_add σ
    have hl := ((h.mul_const d).log (mul_pos (hp q hq) hd).ne').neg
    have he := (((hk.differentiable one_ne_zero) _).hasDerivAt.comp q hl).div h (hp q hq).ne'
    convert he using 1 <;> try rfl
    dsimp [g, Function.comp_apply]
    have hne := (hp q hq).ne'
    field_simp
    ring
  have hc : ContinuousOn g (Set.Icc 0 b) := by
    have he : ContinuousOn (fun q => -log ((σ + q) * d)) (Set.Icc 0 b) :=
      (((continuous_const.add continuous_id').mul continuous_const).continuousOn.log
        (fun q hq => (mul_pos (hp q hq) hd).ne')).neg
    exact ((hk.continuous.comp_continuousOn he).add
      ((hk.continuous_deriv le_rfl).comp_continuousOn he)).div
        ((continuous_const.add continuous_id').pow 2).continuousOn
        (fun q hq => (sq_pos_of_pos (hp q hq)).ne')
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun q => -g q) hb
    (fun q hq => (hh q hq).continuousAt.continuousWithinAt)
    (fun q hq => hh q (Set.Ioo_subset_Icc_self hq))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      (hc.neg.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  rw [intervalIntegral.integral_of_le hb, integral_neg] at hi
  change (∫ q in Set.Ioc 0 b, g q) = _
  rw [neg_eq_iff_eq_neg.mp hi, neg_sub]
  simp only [f, add_zero]

/-- The signed rectangle formula `mixdrop`. -/
theorem massDrop_mixed (hk : ContDiff ℝ 1 k) (hi : Integrable k)
    (hσ : 0 < σ) (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    massDrop k d σ a - massDrop k d (σ + b) a =
      ∫ p in Set.Ioc 0 a, ∫ q in Set.Ioc 0 b,
        (k (-log ((σ + p + q) * d)) + deriv k (-log ((σ + p + q) * d))) /
          (σ + p + q) ^ 2 := by
  have hσ' := add_pos_of_pos_of_nonneg hσ hb
  rw [massDrop, massDrop, ← integral_add_mass hk.continuous hi hσ hd ha,
    ← integral_add_mass hk.continuous hi hσ' hd ha, ← integral_sub
      (density_integrable hk.continuous hσ hd a) (density_integrable hk.continuous hσ' hd a)]
  refine setIntegral_congr_fun measurableSet_Ioc fun p hp => ?_
  rw [density_drop hk (add_pos hσ hp.1) hd hb, add_right_comm σ b p]

end RemovableSingularityLean.OrderedLine
