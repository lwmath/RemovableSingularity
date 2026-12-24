/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassOscillation

/-!
# A small value on the comparison interval controls the value at the ray point

§4. Apply the oscillation estimate between the two points in
either order. The lower bound for the polar weight persists when its
linear comparison function starts at the smaller of the two radii.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory Filter

/-- If the comparison interval contains a value of size at most half the
value at the ray point, the gradient energy alone suffices. -/
theorem mass_small_value (s : ℝ) (hs : 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j w g : ℝ → ℝ) (a b r v L R T : ℝ),
      0 ≤ a → a ≤ b → b ≤ R → r ∈ Icc a R → v ∈ Icc a b → R ≤ T → 0 < L →
      ContinuousOn j (Icc 0 R) → ContinuousOn g (Icc 0 R) →
      (∀ u ∈ Icc 0 R, HasDerivAt w (g u) u) → (∀ u ∈ Icc 0 R, 0 ≤ j u) →
      (∀ u ∈ Icc a (max b r), L / 8 * (u - a) ≤ j u) → |w v| ≤ |w r| / 2 →
      L * |w r| ^ s ≤ C * T ^ (s - 2) * ∫ u in Ioc 0 R, |g u| ^ s * j u := by
  obtain ⟨C, hC, hosc⟩ := mass_oscillation s hs
  refine ⟨8 * 2 ^ s * C, by positivity, ?_⟩
  intro j w g a b r v L R T ha hab hb hr hv hT hL hj hg hw hj₀ hjL hvw
  have hs₀ : 0 < s := by linarith
  have hT₀ := ((ha.trans hab).trans hb).trans hT
  have hmin := le_min hv.1 hr.1
  have hmin₀ := ha.trans hmin
  have hmax := max_le (hv.2.trans hb) hr.2
  have hf₀ : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun u => |g u| ^ s * j u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hj₀ u (Ioc_subset_Icc_self hu))
  have hi₀ := integral_nonneg_of_ae hf₀
  have hd : L / 8 * |w (max v r) - w (min v r)| ^ s ≤
      C * T ^ (s - 2) * ∫ u in Ioc 0 R, |g u| ^ s * j u := by
    have hvr : min v r ≤ max v r := (min_le_left _ _).trans (le_max_left _ _)
    rcases hvr.eq_or_lt with he | hlt
    · rw [he, sub_self, abs_zero, Real.zero_rpow hs₀.ne', mul_zero]
      exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hT₀ _)) hi₀
    have hsub := Icc_subset_Icc hmin₀ hmax
    have hsub' := Ioc_subset_Ioc hmin₀ hmax
    have hL' : 0 < L / 8 := by positivity
    have hx := hosc j w g _ _ _ hlt hL' (hj.mono hsub) (hg.mono hsub)
      (fun u hu => hw u (hsub hu)) (fun u hu =>
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hmin u) hL'.le).trans
          (hjL u (Icc_subset_Icc hmin (max_le_max hv.2 le_rfl) hu)))
    have hf : IntegrableOn (fun u => |g u| ^ s * j u) (Ioc 0 R) :=
      ((hg.abs.rpow_const (fun _ _ => Or.inr hs₀.le)).mul hj).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hi := setIntegral_mono_set hf hf₀ (Eventually.of_forall fun _ => @hsub' _)
    have hlen := (sub_le_self (max v r) hmin₀).trans (hmax.trans hT)
    have hpow := Real.rpow_le_rpow (sub_nonneg.mpr hlt.le) hlen (sub_nonneg.mpr hs.le)
    exact hx.trans ((mul_le_mul_of_nonneg_left hi (mul_nonneg hC.le
      (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hi₀))
  have he : |w (max v r) - w (min v r)| = |w r - w v| := by
    rcases le_total v r with h | h
    · rw [max_eq_right h, min_eq_left h]
    · rw [max_eq_left h, min_eq_right h, abs_sub_comm]
  rw [he] at hd
  have hwr : |w r| ≤ 2 * |w r - w v| := by
    linarith only [hvw, abs_sub_abs_le_abs_sub (w r) (w v)]
  calc
    _ ≤ L * (2 * |w r - w v|) ^ s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hwr hs₀.le) hL.le
    _ = 8 * 2 ^ s * (L / 8 * |w r - w v| ^ s) := by
      rw [Real.mul_rpow zero_le_two (abs_nonneg _)]
      ring
    _ ≤ 8 * 2 ^ s * (C * T ^ (s - 2) * ∫ u in Ioc 0 R, |g u| ^ s * j u) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end RemovableSingularityLean.OneSidedCurvature
