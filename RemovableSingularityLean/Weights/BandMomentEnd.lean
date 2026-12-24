/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusReal
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Field trace on a terminal interval

§7. Integrate the square of the weighted field over
the last sixteenth of the radius in polar coordinates. This interval
lies outside the core. The endpoint Jacobi comparison allows the
density to be frozen there. Absolute continuity along almost every
ray suffices for the field, including at the last minimizing time.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped ENNReal NNReal

local notation "E" => ENNReal.ofReal

/-- D bounds the radial derivative of the field norm. -/
@[expose] noncomputable def bandMomentFieldEnergy (S : Set E3) (s f : E3 → ℝ)
    (Y : E3 → E3) (D : E3 → ℝ) (M : ℝ) (x : E3) : ℝ :=
  f x^2 * (‖Y x‖^2 + s x^2 * D x^2) + M^2 * fluxOrdinaryEnergy S f x

private theorem band_moment_end_step {q s y f u v P D M J j : ℝ} (κ : ℝ)
    (hq : 0 ≤ q) (hs : q ≤ s) (hy : 0 ≤ y) (hM : f ≠ 0 → s*y ≤ M)
    (hu : |u| ≤ P) (hv : |v| ≤ D) (hJ : 0 ≤ J) (hj : J ≤ 2*j) :
    let w := f*y
    let g := u*y + f*v
    |16*J * (1*(w*w) + q*(g*w + w*g))| ≤
      64 * (f^2*(y^2 + s^2*D^2) + M^2*(P^2 + (1+κ^2)*f^2)) * j := by
  intro w g
  let A := f^2*(y^2 + s^2*D^2) + M^2*(P^2 + (1+κ^2)*f^2)
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : |1*(w*w) + q*(g*w+w*g)| ≤ 2*A := by
    by_cases h : f = 0
    · simp only [w,h,zero_mul,mul_zero,add_zero,abs_zero]
      exact mul_nonneg zero_le_two ha
    have h₁ : (q*y)^2 * u^2 ≤ M^2 * P^2 :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hq hy)
        ((mul_le_mul_of_nonneg_right hs hy).trans (hM h)) 2)
        (sq_le_sq.mpr (hu.trans (le_abs_self P))) (sq_nonneg _) (sq_nonneg _)
    have h₂ : f^2 * (q^2 * v^2) ≤ f^2 * (s^2 * D^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hq hs 2)
        (sq_le_sq.mpr (hv.trans (le_abs_self D))) (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have h₃ : 0 ≤ M^2*((1+κ^2)*f^2) := by positivity
    unfold A w g
    apply abs_le.mpr
    constructor
    · linarith only [h₁,h₂,h₃,sq_nonneg (f*y + 2*q*u*y),sq_nonneg (f*y + 2*q*f*v),
        sq_nonneg (f*y)]
    linarith only [h₁,h₂,h₃,sq_nonneg (f*y - 2*q*u*y),sq_nonneg (f*y - 2*q*f*v)]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 16*J by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 16)) hb
    (abs_nonneg _) (by linarith only [hj,hJ])).trans_eq (by unfold A; ring)

theorem band_moment_end {S : Set E3} {s f : E3 → ℝ} {Y : E3 → E3} {D : E3 → ℝ}
    {γ : ℝ → E3} {l T M : ℝ} {j : ℝ → ℝ} {L : ℝ≥0}
    (hl : 0 < l) (ht : 2*l ≤ T) (hs : ∀ t ∈ Icc l T, s (γ t) = l+t)
    (hJ : 0 ≤ j T) (hj : ∀ t ∈ Icc (T - 1/16*(l+T)) T, j T ≤ 2*j t)
    (hf : LipschitzOnWith L (f ∘ γ) (Icc l T))
    (hM : ∀ t ∈ Ioo l T, f (γ t) ≠ 0 → s (γ t) * ‖Y (γ t)‖ ≤ M)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo l T → |deriv (f ∘ γ) t| ≤ ‖gapBaseGradient S f (γ t)‖)
    (hY : f (γ T) ≠ 0 →
      AbsolutelyContinuousOnInterval (fun r => ‖Y (γ r)‖) l T ∧
        ∀ᵐ t : ℝ, t ∈ Ioo l T → |deriv (fun r => ‖Y (γ r)‖) t| ≤ D (γ t)) :
    E (f (γ T)^2 * s (γ T) * ‖Y (γ T)‖^2 * j T) ≤
      E 64 * ∫⁻ t in Ioc l T, E (bandMomentFieldEnergy S s f Y D M (γ t)) * E (j t) := by
  by_cases hn : f (γ T) = 0
  · simp [hn]
  obtain ⟨hy,hdy⟩ := hY hn
  let a := T - 1/16*(l+T)
  have ha : l ≤ a := by unfold a; linarith only [hl,ht]
  have hb : a ≤ T := by unfold a; linarith only [hl,ht]
  have hlt := ha.trans hb
  let z := f ∘ γ
  let y := fun t => ‖Y (γ t)‖
  let w := fun t => z t*y t
  let W := fun t => (16*j T) * ((t-a)*(w t*w t))
  have hz : AbsolutelyContinuousOnInterval z l T :=
    LipschitzOnWith.absolutelyContinuousOnInterval (by rw [uIcc_of_le hlt]; exact hf)
  have hw : AbsolutelyContinuousOnInterval w a T :=
    (hz.mul hy).mono (by rw [uIcc_of_le hb,uIcc_of_le hlt]; exact Icc_subset_Icc_left ha)
  have hp : LipschitzWith 1 (fun t : ℝ => t-a) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
  have hW : AbsolutelyContinuousOnInterval W a T :=
    (hp.lipschitzOnWith.absolutelyContinuousOnInterval.mul (hw.mul hw)).const_mul _
  have he : (∫ t in Ioc a T, deriv W t) = f (γ T)^2 * s (γ T) * ‖Y (γ T)‖^2 * j T := by
    rw [← intervalIntegral.integral_of_le hb,hW.integral_deriv_eq_sub,hs T (right_mem_Icc.mpr hlt)]
    simp only [W,w,z,y,a,Function.comp_apply]
    ring
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set (Ioc_subset_Ioc_left ha)) (E 64))
  rw [← he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hz.ae_differentiableAt,hy.ae_differentiableAt,hd,hdy] with t hz' hy' hd' hdy' hu
  have hi : t ∈ Ioo l T := ⟨ha.trans_lt hu.1,hu.2⟩
  have ht' : t ∈ uIcc l T := by rw [uIcc_of_le hlt]; exact Ioo_subset_Icc_self hi
  have hg := (hz' ht').hasDerivAt.mul (hy' ht').hasDerivAt
  have hdw := (((hasDerivAt_id' t).sub_const a).mul (hg.mul hg)).const_mul (16*j T)
  have hq : t-a ≤ s (γ t) := by rw [hs _ (Ioo_subset_Icc_self hi)]; linarith only [ha,hl]
  have h₀ : 0 ≤ bandMomentFieldEnergy S s f Y D M (γ t) := by
    unfold bandMomentFieldEnergy fluxOrdinaryEnergy
    positivity
  rw [Real.eNorm_eq_ofReal_abs,show deriv W t = _ from hdw.deriv,
    ← ENNReal.ofReal_mul h₀,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64),← mul_assoc (64:ℝ)]
  exact ENNReal.ofReal_le_ofReal (band_moment_end_step (gapBaseCurvature S (γ t))
    (sub_nonneg.mpr hu.1.le) hq (norm_nonneg _) (hM t hi) (hd' hi) (hdy' hi)
    hJ (hj t (Ioo_subset_Icc_self hu)))

end RemovableSingularityLean.Weights
