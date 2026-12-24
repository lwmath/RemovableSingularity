/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Translating the cumulative terminal profile

The terminal cumulative distribution can be estimated directly at
two configurations. The loss of atoms on either side costs an increment
of the primitive of the profile. A translation in the bias variable
leaves only two boundary intervals in the integral of each increment.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {k : ℝ → ℝ} {a b d L J w δ r σ : ℝ}

private theorem cumulative_sub (hi : Integrable k) (hab : a ≤ b) :
    cumulative k b - cumulative k a = ∫ z in Set.Ioc a b, k z := by
  rw [cumulative, ← Set.Iic_union_Ioc_eq_Iic hab, setIntegral_union
    (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
    cumulative, add_sub_cancel_left]

theorem monotone_cumulative (hi : Integrable k) (hp : ∀ v, 0 ≤ k v) :
    Monotone (cumulative k) := by
  intro a b hab
  rw [← sub_nonneg, cumulative_sub hi hab]
  exact integral_nonneg hp

/-- An upper bound for change in the distribution function under
a multiplicative loss of mass at the cutoff. -/
theorem cumulative_mass_perturb (hi : Integrable k) (hp : ∀ v, 0 ≤ k v)
    (hb : ∀ v, k v ≤ w) (hd : 0 < d) (hδ : 0 ≤ δ)
    (ha : 0 < a) (hb' : 0 < b) (h : a ≤ exp δ * b) :
    cumulative k (-log (b * d)) - cumulative k (-log (a * d)) ≤ w * δ := by
  let v := -log (a * d)
  have he : -log (b * d) ≤ v + δ := by
    have hh := log_le_log ha h
    rw [log_mul (exp_pos _).ne' hb'.ne', log_exp] at hh
    unfold v
    rw [log_mul ha.ne' hd.ne', log_mul hb'.ne' hd.ne']
    linarith only [hh]
  refine (sub_le_sub (monotone_cumulative hi hp he) (le_refl (cumulative k v))).trans ?_
  · rw [cumulative_sub hi (le_add_of_nonneg_right hδ)]
    calc
      _ ≤ ∫ _ in Set.Ioc v (v + δ), w := by
        exact setIntegral_mono_on hi.integrableOn
          ((continuous_const (y := w)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          measurableSet_Ioc (fun z _ => hb z)
      _ = _ := by
        rw [setIntegral_const, volume_real_Ioc, add_sub_cancel_left, max_eq_left hδ,
          smul_eq_mul, mul_comm]

/-- Primitive in the lower mass coordinate at fixed time factor `d`. -/
@[expose] noncomputable def residualProfile (L J d w : ℝ) : ℝ → ℝ :=
  cumulative (terminalProfile (exp (-L - J) / d) (exp (-L + J) / d) w)

theorem monotone_residualProfile (hd : 0 < d) (hw : 0 ≤ w) (L J : ℝ) :
    Monotone (residualProfile L J d w) :=
  monotone_cumulative (integrable_terminalProfile (div_pos (exp_pos _) hd) _ _)
    (terminalProfile_nonneg (div_pos (exp_pos _) hd) hw _)

theorem abs_residualProfile_le (hd : 0 < d) (hw : 0 ≤ w) (hJ : 0 ≤ J)
    (L r : ℝ) : |residualProfile L J d w r| ≤ w * (1 + 2 * J) := by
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
  have hp := terminalProfile_nonneg hl hw h
  have hn : 0 ≤ residualProfile L J d w r := integral_nonneg hp
  rw [abs_of_nonneg hn, ← hlog, ← integral_terminalProfile hl hlh]
  exact setIntegral_le_integral hf (Eventually.of_forall hp)

theorem cumulative_loss_le_residualProfile (hk : Continuous k) (hi : Integrable k)
    (hd : 0 < d) (hw : 0 ≤ w)
    (hs : ∀ v, k v ≠ 0 → v ∈ Set.Icc (L - J) (L + J)) (hb : ∀ v, k v ≤ w)
    (ha : 0 < a) (hab : a ≤ b) (hσ : 0 ≤ σ) :
    cumulative k (-log ((a + σ) * d)) - cumulative k (-log ((b + σ) * d)) ≤
      residualProfile L J d w b - residualProfile L J d w a := by
  have h := massDrop_le_integral_terminalProfile hk hi hd hw hs hb ha
    (le_add_of_nonneg_right hσ) (sub_nonneg.mpr hab)
  rw [massDrop, add_right_comm a σ, show a + (b - a) = b by ring] at h
  unfold residualProfile
  rw [cumulative_sub (integrable_terminalProfile (div_pos (exp_pos _) hd) _ _) hab]
  exact h

private theorem integral_bias_shift_le {F : ℝ → ℝ} {D : ℝ}
    (hi : ∀ a b, IntervalIntegrable F volume a b) (hb : ∀ t, |F t| ≤ D) (δ : ℝ) :
    (∫ u : Bias, F u - F ((u : ℝ) + δ) ∂biasMeasure) ≤ 4 * D * |δ| := by
  let a := (1 / 4 : ℝ)
  let b := (3 / 4 : ℝ)
  have he (r : ℝ) : |∫ v in r..r + δ, F v| ≤ D * |δ| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := r) (b := r + δ) (f := F) (C := D)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hb z)
    rwa [Real.norm_eq_abs, add_sub_cancel_left] at h
  have hh : IntervalIntegrable (fun z => F (z + δ)) volume a b := by
    simpa only [add_sub_cancel_right] using (hi (a + δ) (b + δ)).comp_add_right δ
  rw [biasMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    smul_eq_mul, integral_subtype_comap measurableSet_Icc (fun z => F z - F (z + δ)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show a ≤ b by norm_num [a, b]),
    intervalIntegral.integral_sub (hi a b) hh, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm (hi a b) (hi (a + δ) (b + δ))
      (hi a (a + δ))]
  linarith only [(abs_le.mp (he a)).2, (abs_le.mp (he b)).1]

/-- Shifting one side of the admitted mass by `δ` costs at most a
constant times `|δ|` in the averaged terminal remainder. -/
theorem integral_residualProfile_shift_le (hd : 0 < d) (hw : 0 ≤ w) (hJ : 0 ≤ J)
    (L δ : ℝ) {f : ℝ → ℝ} (hf : Monotone f ∨ Antitone f) :
    let F := fun z => residualProfile L J d w (f z)
    Integrable (fun u : Bias => F u - F ((u : ℝ) + δ)) biasMeasure ∧
    (∫ u : Bias, F u - F ((u : ℝ) + δ) ∂biasMeasure) ≤ 4 * (w * (1 + 2 * J)) * |δ| := by
  intro F
  have hm := monotone_residualProfile hd hw L J
  have hm' : Monotone F ∨ Antitone F :=
    hf.imp (fun h => hm.comp h) (fun h => hm.comp_antitone h)
  have hme : Measurable F := hm'.elim (fun h => h.measurable) (fun h => h.measurable)
  have hb (t : ℝ) : |F t| ≤ w * (1 + 2 * J) := abs_residualProfile_le hd hw hJ L (f t)
  have hi (g : Bias → ℝ) (hg : Measurable g) : Integrable (fun u => F (g u)) biasMeasure :=
    (integrable_const (w * (1 + 2 * J))).mono' (hme.comp hg).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb _)
  refine ⟨(hi _ measurable_subtype_coe).sub (hi _ (measurable_subtype_coe.add measurable_const)),
    integral_bias_shift_le ?_ hb δ⟩
  intro a b
  exact hm'.elim (fun h => h.intervalIntegrable) (fun h => h.intervalIntegrable)

end RemovableSingularityLean.OrderedLine
