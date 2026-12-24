/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthRate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An upper bound for the dyadic growth rate

§3. The additive one inside the logarithm is retained even
when some annuli are empty.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Real
open scoped Topology

theorem growth_rate_upper {a : ℕ → ℝ} {C p : ℝ} (ha : ∀ j, 0 ≤ a j) (hp : 0 ≤ p)
    (h : ∀ᶠ j : ℕ in atTop, a j ≤ C * exp (p * ((j : ℝ) * log 2))) :
    IsBoundedUnder (· ≤ ·) atTop (dyadicRate a) ∧ limsup (dyadicRate a) atTop ≤ p := by
  let L : ℕ → ℝ := fun j => p + log (1 + |C|) / log 2 / j
  have ht : Tendsto L atTop (𝓝 p) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := p)).add
      (tendsto_const_div_atTop_nhds_zero_nat (log (1 + |C|) / log 2))
  have hl : 0 < log 2 := log_pos one_lt_two
  have hle : dyadicRate a ≤ᶠ[atTop] L := by
    filter_upwards [h,eventually_gt_atTop 0] with j hj hj₀
    have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj₀
    let u := p * ((j : ℝ) * log 2)
    have h₁ : 1 + a j ≤ (1 + |C|) * exp u := by
      have he : 1 ≤ exp u := one_le_exp_iff.mpr (by unfold u; positivity)
      change a j ≤ C * exp u at hj
      linarith only [he,hj,mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos u).le]
    have h₂ := log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (ha j)) h₁
    rw [log_mul (by positivity) (exp_pos u).ne',log_exp] at h₂
    refine (div_le_div_of_nonneg_right h₂ (mul_pos hj' hl).le).trans_eq ?_
    unfold u L
    field_simp
    ring
  have hb : IsBoundedUnder (· ≥ ·) atTop (dyadicRate a) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (dyadic_rate_nonneg ha))⟩
  refine ⟨?_,(limsup_le_limsup hle hb.isCoboundedUnder_le ht.isBoundedUnder_le).trans_eq
    ht.limsup_eq⟩
  obtain ⟨b,hb'⟩ := ht.isBoundedUnder_le
  exact ⟨b,eventually_map.mpr (hle.trans (eventually_map.mp hb'))⟩

end RemovableSingularityLean.RemovalCriteria
