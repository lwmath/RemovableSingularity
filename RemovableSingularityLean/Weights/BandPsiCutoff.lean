/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPsiBounds
public import RemovableSingularityLean.Weights.BandRimLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The logarithmic slope on the current transition region

§6. With the next scale divided by 1000 as the
break point, every fixed enlargement of the current rim is in the
half-exponent region for sufficiently large M.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory
open scoped Topology ContDiff Interval

theorem band_psi_cutoff {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0)
    {δ δ' η H : ℝ} (hd : 0 < δ) (hstep : δ' / δ ≤ 1 / 4) (hη : 0 < η) (hH : 0 < H) :
    ∀ᶠ M : ℝ in atTop, ∀ s ∈ Ioc 0 (H * bandCutoff (δ*M)),
      let t := bandCutoff (δ'*M) / 1000
      HasDerivAt (fun v => log (bandPsi φ η t (exp v))) (-(η/2)) (log s) := by
  let R := log H + log 1000 + 32/η
  filter_upwards [eventually_ge_atTop (2000*R / δ),eventually_ge_atTop 0] with M hM hm
  intro s hs t
  have ha := (div_le_iff₀' hd).mp hM
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hstep) hm
  have hlog := log_le_log hs.1 hs.2
  rw [bandCutoff,log_mul hH.ne' (exp_pos _).ne',log_exp] at hlog
  have ht : log t = -(1/1000) * (δ'*M) - log 1000 := by
    unfold t
    rw [bandCutoff,log_div (exp_pos _).ne' (by norm_num),log_exp]
  have hle : log s - log t ≤ -(32/η) := by
    unfold R at ha
    linarith only [hlog,ha,hb,ht,mul_nonneg hd.le hm]
  have he := band_psi_deriv hc η t (log s)
  have hc' : η / 32 * (log s - log t) ≤ -1 := by
    refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ η / 32)).trans_eq ?_
    field_simp
  rwa [hl _ hc',add_zero,mul_one] at he

theorem band_psi_comparable {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    {H B d s η : ℝ} (hH : 0 < H) (hB : 0 < B) (hd : 0 < d) (hs : 0 < s) (hη : 0 < η)
    (L L' : ℝ) (hu : s ≤ H * bandCutoff L) (hb : d ≤ B * s) :
    bandPsi φ η (bandCutoff L' / 1000) s * d ^ η ≤
      B ^ η * exp 16 * (1000*H) ^ (η/2) * (bandCutoff L / bandCutoff L') ^ (η/2) := by
  have hp : 0 < bandCutoff L' := exp_pos _
  have ht : 0 < bandCutoff L' / 1000 := by positivity
  have h₁ := band_psi_gain hc hm hl hr ht hs η
  have h₂ : s / (bandCutoff L' / 1000) ≤ 1000*H * (bandCutoff L / bandCutoff L') := by
    refine (div_le_div_of_nonneg_right hu ht.le).trans_eq ?_
    ring
  have h₃ := rpow_le_rpow (div_pos hs ht).le h₂ (half_pos hη).le
  rw [mul_rpow (by positivity) (div_pos (show 0 < bandCutoff L from exp_pos _) hp).le] at h₃
  have h₄ := rpow_le_rpow hd.le hb hη.le
  rw [mul_rpow hB.le hs.le] at h₄
  refine (mul_le_mul_of_nonneg_left h₄ (show 0 < bandPsi φ η (bandCutoff L' / 1000) s from exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le))
    (rpow_nonneg hB.le _)).trans_eq (by ring)

end RemovableSingularityLean.Weights
