/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted estimate on the last half of a ray

§5. Compare each value with the terminal value by
absolute continuity. Monotonicity transfers the square root of the
starting weight into the derivative integral. Cauchy–Schwarz then
controls the increment even where the weight vanishes.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal NNReal

local notation "E" => ENNReal.ofReal

private theorem flux_tail_cs {t T : ℝ} {h : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioc t T))) :
    (∫⁻ u in Ioc t T, h u)^2 ≤ E (T-t) * ∫⁻ u in Ioc t T, (h u)^2 := by
  have hc : (∫⁻ u in Ioc t T, h u) ≤
      E (T-t) ^ (1 / (2 : ℝ)) * (∫⁻ u in Ioc t T, (h u)^2) ^ (1 / (2 : ℝ)) := by
    simpa [Real.volume_Ioc,ENNReal.rpow_two] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        (f := fun _ => 1) aemeasurable_const hh
  have he (z : ℝ≥0∞) : (z ^ (1 / (2 : ℝ)))^2 = z := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ two_ne_zero,ENNReal.rpow_one]
  refine (ENNReal.pow_le_pow_left hc).trans_eq ?_
  rw [mul_pow,he,he]

private theorem flux_tail_increment {l T t : ℝ} {j f : ℝ → ℝ} {L : ℝ≥0}
    (hj : ContinuousOn j (Icc l T)) (hm : MonotoneOn j (Icc l T))
    (hp : ∀ u ∈ Icc l T, 0 ≤ j u) (hf : LipschitzOnWith L f (Icc l T))
    (ht : t ∈ Icc l T) :
    E ((f T - f t)^2) * E (j t) ≤
      E (T-t) * ∫⁻ u in Ioc l T, E ((deriv f u)^2) * E (j u) := by
  let h := fun u => E |deriv f u| * E (Real.sqrt (j u))
  have hs : Ioc t T ⊆ Icc l T := fun _ hu => ⟨ht.1.trans hu.1.le,hu.2⟩
  have hh : AEMeasurable h (volume.restrict (Ioc t T)) :=
    ((continuous_abs.measurable.comp (measurable_deriv f)).ennreal_ofReal.aemeasurable).mul
      (((hj.mono hs).sqrt.aemeasurable measurableSet_Ioc).ennreal_ofReal)
  have he (u) (hu : u ∈ Icc l T) : E (Real.sqrt (j u)) ^ 2 = E (j u) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (hp u hu)]
  have hv := flux_arc_variation ht.2 (hf.mono (Icc_subset_Icc ht.1 le_rfl))
    (w := fun u => E |deriv f u|) (Filter.Eventually.of_forall fun _ _ => le_rfl)
  have hb : E |f T - f t| * E (Real.sqrt (j t)) ≤ ∫⁻ u in Ioc t T, h u := by
    refine (mul_le_mul_left hv _).trans ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc fun u hu =>
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hm ht (hs hu) hu.1.le))) _
  have hsq := (ENNReal.pow_le_pow_left hb).trans (flux_tail_cs hh)
  rw [mul_pow,he t ht,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs] at hsq
  refine hsq.trans (mul_le_mul_right ?_ _)
  refine le_trans (setLIntegral_mono' measurableSet_Ioc ?_)
    (lintegral_mono_set (Ioc_subset_Ioc_left ht.1))
  intro u hu
  unfold h
  rw [mul_pow,he u (hs hu),← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem flux_tail_integral {l T : ℝ} {j f : ℝ → ℝ} {L : ℝ≥0} (hl : 0 < l)
    (hT : 2*l ≤ T) (hj : ContinuousOn j (Icc l T)) (hm : MonotoneOn j (Icc l T))
    (hp : ∀ t ∈ Icc l T, 0 ≤ j t) (hf : LipschitzOnWith L f (Icc l T)) :
    (∫⁻ t in Ioc (T/2) T, E (f t ^ 2 / (l+t)^2) * E (j t)) ≤
      E 16 * (E (f T ^ 2 / (l+T)) * E (j T) +
        ∫⁻ t in Ioc l T, E ((deriv f t)^2) * E (j t)) := by
  let W := ∫⁻ t in Ioc l T, E ((deriv f t)^2) * E (j t)
  let B := E (f T ^ 2 / (l+T)) * E (j T) + W
  have hT' : l ≤ T := by linarith only [hl,hT]
  have hpos : 0 < l+T := by linarith only [hl,hT']
  have hb (t) (ht : t ∈ Icc l T) : E (f t ^ 2) * E (j t) ≤ E (2*(l+T)) * B := by
    have hsq : f t ^ 2 ≤ 2*f T ^ 2 + 2*(f T - f t)^2 := by
      nlinarith only [sq_nonneg (2*f T - f t)]
    have hi : E ((f T - f t)^2) * E (j t) ≤ E (l+T) * W :=
      (flux_tail_increment hj hm hp hf ht).trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (by linarith only [hl,ht.1])) _)
    have hjT := ENNReal.ofReal_le_ofReal (hm ht (right_mem_Icc.mpr hT') ht.2)
    have he : E (l+T) * E (f T ^ 2 / (l+T)) = E (f T ^ 2) := by
      rw [← ENNReal.ofReal_mul hpos.le,mul_div_cancel₀ _ hpos.ne']
    refine (mul_le_mul_left ((ENNReal.ofReal_le_ofReal hsq).trans ENNReal.ofReal_add_le)
      (E (j t))).trans ?_
    unfold B
    rw [ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_mul two_pos.le,
      add_mul,mul_add,mul_assoc,mul_assoc,mul_assoc,mul_assoc,← mul_assoc (E (l+T)) _ (E (j T)),he]
    exact add_le_add (mul_le_mul_right (mul_le_mul_right hjT _) _) (mul_le_mul_right hi _)
  refine le_trans (b := ∫⁻ _ in Ioc (T/2) T, E (16/(l+T)) * B) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have ht' : t ∈ Icc l T := ⟨by linarith only [hT,ht.1],ht.2⟩
    have htpos : 0 < l+t := by linarith only [ht'.1,hl]
    have hscale : 2*(l+T) * ((l+t)^2)⁻¹ ≤ 16/(l+T) := by
      rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hpos]
      have h := pow_le_pow_left₀ hpos.le (show l+T ≤ 2*(l+t) by linarith only [ht.1,hl]) 2
      nlinarith only [h,sq_nonneg (l+t)]
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),mul_right_comm]
    refine (mul_le_mul_left (hb t ht') _).trans ?_
    rw [mul_right_comm _ B,← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hscale) _
  rw [setLIntegral_const,Real.volume_Ioc,mul_right_comm _ B,← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) B
  rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
  linarith only [hl,hT']

end RemovableSingularityLean.IntrinsicFlux
