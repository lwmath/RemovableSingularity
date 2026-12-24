/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The density bound for terminal drops

At fixed final time, all the drops on a given side can be charged to
disjoint intervals of the cumulative mass on that side. The majorant
is constant up to the lower mass threshold and reciprocal up to the
upper threshold. Its integral does not depend on either time or center.
-/

public section

open Finset MeasureTheory Real Filter Topology

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ T d L J C l h w a σ r : ℝ}

/-- The terminal density majorant, with the two mass thresholds
`l` and `h`, and the pointwise density bound `w`. -/
@[expose] noncomputable def terminalProfile (l h w : ℝ) : ℝ → ℝ :=
  (Set.Ioc 0 h).indicator (fun z => w / max z l)

theorem terminalProfile_nonneg (hl : 0 < l) (hw : 0 ≤ w) (h z : ℝ) :
    0 ≤ terminalProfile l h w z :=
  Set.indicator_nonneg (fun z _ => div_nonneg hw (hl.le.trans (le_max_right z l))) z

theorem integrable_terminalProfile (hl : 0 < l) (h w : ℝ) :
    Integrable (terminalProfile l h w) := by
  have hc : Continuous (fun z : ℝ => w / max z l) :=
    continuous_const.div (continuous_id'.max continuous_const)
      fun z => (hl.trans_le (le_max_right z l)).ne'
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

theorem integral_terminalProfile (hl : 0 < l) (hlh : l ≤ h) (w : ℝ) :
    (∫ z, terminalProfile l h w z) = w * (1 + log (h / l)) := by
  have hc : Continuous (fun z : ℝ => w / max z l) :=
    continuous_const.div (continuous_id'.max continuous_const)
      fun z => (hl.trans_le (le_max_right z l)).ne'
  have hi (a b : ℝ) : IntegrableOn (fun z => w / max z l) (Set.Ioc a b) :=
    hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : Disjoint (Set.Ioc (0 : ℝ) l) (Set.Ioc l h) :=
    Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have h₁ : (∫ z in Set.Ioc 0 l, w / max z l) = w := by
    calc
      _ = ∫ _ in Set.Ioc 0 l, w / l := setIntegral_congr_fun measurableSet_Ioc
        fun z hz => by rw [max_eq_right hz.2]
      _ = w := by rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hl.le,
        smul_eq_mul, mul_div_cancel₀ _ hl.ne']
  have h₂ : (∫ z in Set.Ioc l h, w / max z l) = w * log (h / l) := by
    calc
      _ = ∫ z in Set.Ioc l h, w * z⁻¹ := setIntegral_congr_fun measurableSet_Ioc
        fun z hz => by rw [max_eq_left hz.1.le, div_eq_mul_inv]
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hlh, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hl (hl.trans_le hlh)]
  rw [terminalProfile, integral_indicator measurableSet_Ioc, ← Set.Ioc_union_Ioc_eq_Ioc hl.le hlh,
    setIntegral_union hs measurableSet_Ioc (hi 0 l) (hi l h), h₁, h₂, mul_add, mul_one]

/-- Pointwise comparison for any mass coordinate lying below the
actual admitted mass. -/
theorem terminal_density_le (hd : 0 < d) (hw : 0 ≤ w)
    (hs : ∀ v, k v ≠ 0 → v ∈ Set.Icc (L - J) (L + J)) (hb : ∀ v, k v ≤ w)
    (hr : 0 < r) (hrσ : r ≤ σ) :
    k (-log (σ * d)) / σ ≤
      terminalProfile (exp (-L - J) / d) (exp (-L + J) / d) w r := by
  have hl := div_pos (exp_pos (-L - J)) hd
  by_cases hk : k (-log (σ * d)) = 0
  · rw [hk, zero_div]
    exact terminalProfile_nonneg hl hw _ _
  obtain ⟨hlv, hvh⟩ := hs _ hk
  have hp := mul_pos (hr.trans_le hrσ) hd
  have hlσ : exp (-L - J) / d ≤ σ :=
    (div_le_iff₀ hd).mpr ((le_log_iff_exp_le hp).mp (by linarith only [hvh]))
  have hσh : σ ≤ exp (-L + J) / d :=
    (le_div_iff₀ hd).mpr ((log_le_iff_le_exp hp).mp (by linarith only [hlv]))
  rw [terminalProfile, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr, hrσ.trans hσh⟩)]
  exact div_le_div₀ hw (hb _) (hr.trans_le (le_max_left _ _)) (max_le hrσ hlσ)

/-- A single terminal drop is bounded by the integral of the
profile over its own cumulative mass interval. -/
theorem massDrop_le_integral_terminalProfile (hk : Continuous k) (hi : Integrable k)
    (hd : 0 < d) (hw : 0 ≤ w)
    (hs : ∀ v, k v ≠ 0 → v ∈ Set.Icc (L - J) (L + J)) (hb : ∀ v, k v ≤ w)
    (hr : 0 < r) (hrσ : r ≤ σ) (ha : 0 ≤ a) :
    massDrop k d σ a ≤ ∫ z in Set.Ioc r (r + a),
      terminalProfile (exp (-L - J) / d) (exp (-L + J) / d) w z := by
  let F := terminalProfile (exp (-L - J) / d) (exp (-L + J) / d) w
  have hf : Integrable F := integrable_terminalProfile (div_pos (exp_pos _) hd) _ _
  have hp := hr.trans_le hrσ
  have hc : ContinuousOn (fun q => k (-log ((σ + q) * d)) / (σ + q)) (Set.Icc 0 a) := by
    refine (hk.comp_continuousOn
      ((((continuous_const.add continuous_id').mul continuous_const).continuousOn.log ?_).neg)).div
      (continuous_const.add continuous_id').continuousOn ?_
    · exact fun q hq => (mul_pos (add_pos_of_pos_of_nonneg hp hq.1) hd).ne'
    · exact fun q hq => (add_pos_of_pos_of_nonneg hp hq.1).ne'
  rw [massDrop, ← integral_add_mass hk hi hp hd ha]
  calc
    _ ≤ ∫ q in Set.Ioc 0 a, F (r + q) := by
      refine setIntegral_mono_on (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (hf.comp_add_left r).integrableOn measurableSet_Ioc fun q hq => ?_
      exact terminal_density_le hd hw hs hb (add_pos hr hq.1) (add_le_add_left hrσ q)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_comp_add_left,
        add_zero, intervalIntegral.integral_of_le (le_add_of_nonneg_right ha)]

/-- Total cost of any disjoint family of intervals of admitted mass
on one side at the terminal time. -/
theorem sum_massDrop_le_profile (hk : Continuous k) (hi : Integrable k)
    (hd : 0 < d) (hw : 0 ≤ w) (hJ : 0 ≤ J)
    (hs : ∀ v, k v ≠ 0 → v ∈ Set.Icc (L - J) (L + J)) (hb : ∀ v, k v ≤ w)
    (r σ : ℝ → ℝ) (hm : ∀ y ∈ s, 0 ≤ m y)
    (hr : ∀ y ∈ s, 0 < r y) (hrσ : ∀ y ∈ s, r y ≤ σ y)
    (hdis : (s : Set ℝ).PairwiseDisjoint (fun y => Set.Ioc (r y) (r y + m y))) :
    ∑ y ∈ s, massDrop k d (σ y) (m y) ≤ w * (1 + 2 * J) := by
  let l := exp (-L - J) / d
  let h := exp (-L + J) / d
  have hl : 0 < l := div_pos (exp_pos _) hd
  have hlh : l ≤ h := div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [hJ])) hd.le
  have hlog : log (h / l) = 2 * J := by
    rw [log_div (hl.trans_le hlh).ne' hl.ne']
    dsimp only [h, l]
    rw [log_div (exp_pos _).ne' hd.ne', log_div (exp_pos _).ne' hd.ne', log_exp, log_exp]
    ring
  have hf := integrable_terminalProfile hl h w
  calc
    _ ≤ ∑ y ∈ s, ∫ z in Set.Ioc (r y) (r y + m y), terminalProfile l h w z :=
      sum_le_sum fun y hy => massDrop_le_integral_terminalProfile hk hi hd hw hs hb
        (hr y hy) (hrσ y hy) (hm y hy)
    _ ≤ ∫ z, terminalProfile l h w z := by
      rw [← integral_biUnion_finset s (s := fun y => Set.Ioc (r y) (r y + m y))
        (fun _ _ => measurableSet_Ioc) hdis (fun _ _ => hf.integrableOn)]
      exact setIntegral_le_integral hf (Eventually.of_forall (terminalProfile_nonneg hl hw h))
    _ = _ := by rw [integral_terminalProfile hl hlh, hlog]

end RemovableSingularityLean.OrderedLine
