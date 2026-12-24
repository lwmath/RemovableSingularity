/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Oscillation along a ray with a linear lower bound for the polar weight

§4. Hölder's inequality splits off the power of the distance
from the left endpoint. Its conjugate power is integrable precisely when
the exponent of the energy is greater than two.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory Filter

private theorem mass_root {μ : Measure ℝ} {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) :
    (0 ≤ᵐ[μ] fun x => f x ^ p⁻¹) ∧ MemLp (fun x => f x ^ p⁻¹) (ENNReal.ofReal p) μ ∧
      (∫ x, (f x ^ p⁻¹) ^ p ∂μ) = ∫ x, f x ∂μ := by
  have hroot : 0 ≤ᵐ[μ] fun x => f x ^ p⁻¹ :=
    hf₀.mono fun _ hx => Real.rpow_nonneg hx _
  refine ⟨hroot, ?_, integral_congr_ae (hf₀.mono fun _ hx => Real.rpow_inv_rpow hx hp.ne')⟩
  have hm := (memLp_one_iff_integrable.mpr hf).norm_rpow_div (ENNReal.ofReal p)⁻¹
  rw [one_div, inv_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le] at hm
  apply hm.ae_eq
  filter_upwards [hf₀] with x hx
  rw [Real.norm_of_nonneg hx]

private theorem mass_holder {μ : Measure ℝ} {f g h : ℝ → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : Integrable f μ) (hh : Integrable h μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hh₀ : 0 ≤ᵐ[μ] h)
    (he : ∀ᵐ x ∂μ, |g x| = f x ^ p⁻¹ * h x ^ q⁻¹) :
    |∫ x, g x ∂μ| ^ p ≤ (∫ x, f x ∂μ) * (∫ x, h x ∂μ) ^ (p - 1) := by
  obtain ⟨h₁, hf', ef⟩ := mass_root hpq.pos hf hf₀
  obtain ⟨h₂, hh', eh⟩ := mass_root hpq.symm.pos hh hh₀
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg hpq h₁ h₂ hf' hh'
  rw [← integral_congr_ae he, ef, eh, one_div, one_div] at hi
  have hle := Real.rpow_le_rpow (abs_nonneg _) (abs_integral_le_integral_abs.trans hi) hpq.nonneg
  have hf₁ := integral_nonneg_of_ae hf₀
  have hh₁ := integral_nonneg_of_ae hh₀
  rwa [Real.mul_rpow (Real.rpow_nonneg hf₁ _) (Real.rpow_nonneg hh₁ _),
    Real.rpow_inv_rpow hf₁ hpq.ne_zero, ← Real.rpow_mul hh₁, mul_comm q⁻¹,
    ← div_eq_mul_inv, hpq.div_conj_eq_sub_one] at hle

/-- The same estimate applies at the center of the ray and after the
last crossing of a prescribed slope, using the corresponding lower bound. -/
theorem mass_oscillation (s : ℝ) (hs : 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j w g : ℝ → ℝ) (a b L : ℝ), a < b → 0 < L →
      ContinuousOn j (Icc a b) → ContinuousOn g (Icc a b) →
      (∀ u ∈ Icc a b, HasDerivAt w (g u) u) →
      (∀ u ∈ Icc a b, L * (u - a) ≤ j u) →
      L * |w b - w a| ^ s ≤ C * (b - a) ^ (s - 2) * ∫ u in Ioc a b, |g u| ^ s * j u := by
  let r := -(s - 1)⁻¹
  let q := Real.conjExponent s
  have hpq : s.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  have hr : -1 < r := neg_lt_neg ((inv_lt_one₀ hpq.sub_one_pos).mpr (by linarith))
  have hr₁ : 0 < r + 1 := by linarith
  have hc : 0 < (r + 1)⁻¹ ^ (s - 1) := by positivity
  refine ⟨_, hc, ?_⟩
  intro j w g a b L hab hL hj hg hw hjl
  have ha := sub_pos.mpr hab
  have hg' : ContinuousOn (fun u => |g u| ^ s) (Icc a b) :=
    hg.abs.rpow_const (fun _ _ => Or.inr hpq.nonneg)
  have hf : IntegrableOn (fun u => |g u| ^ s * (u - a)) (Ioc a b) :=
    (hg'.mul (continuousOn_id.sub continuousOn_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hi : IntegrableOn (fun u => (u - a) ^ r) (Ioc a b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - a) hr).comp_sub_right a
  have hosc : |w b - w a| ^ s ≤ (∫ u in Ioc a b, |g u| ^ s * (u - a)) *
      (∫ u in Ioc a b, (u - a) ^ r) ^ (s - 1) := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := w) (f' := g) (a := a) (b := b) (by rwa [uIcc_of_le hab.le])
      (hg.intervalIntegrable_of_Icc hab.le)
    rw [← hft, intervalIntegral.integral_of_le hab.le]
    refine mass_holder hpq hf hi ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sub_nonneg.mpr hu.1.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact Real.rpow_nonneg (sub_nonneg.mpr hu.1.le) _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' := sub_pos.mpr hu.1
      have hsum : s⁻¹ + r * q⁻¹ = 0 := by
        have he : s⁻¹ = (s - 1)⁻¹ * q⁻¹ := by rw [← mul_inv, hpq.sub_one_mul_conj]
        rw [he, show r = -(s - 1)⁻¹ from rfl, neg_mul, add_neg_cancel]
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) hu'.le,
        Real.rpow_rpow_inv (abs_nonneg _) hpq.ne_zero, mul_assoc,
        ← Real.rpow_mul hu'.le, ← Real.rpow_add hu', hsum, Real.rpow_zero, mul_one]
  have hi' : (∫ u in Ioc a b, (u - a) ^ r) ^ (s - 1) =
      (r + 1)⁻¹ ^ (s - 1) * (b - a) ^ (s - 2) := by
    have he : (r + 1) * (s - 1) = s - 2 := by
      rw [add_mul, show r = -(s - 1)⁻¹ from rfl, neg_mul, inv_mul_cancel₀ hpq.sub_one_ne_zero]
      ring
    rw [← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_sub_right (fun x => x ^ r), sub_self,
      integral_rpow (Or.inl hr), Real.zero_rpow hr₁.ne', sub_zero, div_eq_mul_inv,
      Real.mul_rpow (Real.rpow_nonneg ha.le _) (inv_nonneg.mpr hr₁.le),
      ← Real.rpow_mul ha.le, he, mul_comm]
  have hcomp : L * (∫ u in Ioc a b, |g u| ^ s * (u - a)) ≤
      ∫ u in Ioc a b, |g u| ^ s * j u := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hf.integrable.const_mul L)
      ((hg'.mul hj).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hjl u (Ioc_subset_Icc_self hu))
      (Real.rpow_nonneg (abs_nonneg _) _)
  rw [hi', mul_comm] at hosc
  refine (mul_le_mul_of_nonneg_left hosc hL.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hcomp (mul_nonneg hc.le (Real.rpow_nonneg ha.le _))

end RemovableSingularityLean.OneSidedCurvature
