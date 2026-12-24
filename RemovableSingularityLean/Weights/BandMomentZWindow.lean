/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentComparison
public import RemovableSingularityLean.Weights.BandMomentDensity
public import RemovableSingularityLean.Weights.BandCubeRayMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The entering height cost and the outgoing gradient

§7. Use the logarithmic comparison only to bring the
height energy into the common norm. Integrability of the new field
uses the pointwise gradient estimate at fixed terminal exponent.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric LocalGeometry OneSidedCurvature MeasureTheory
open scoped ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})

theorem band_moment_z_integrable {S : Set E3} {δ : ℕ → ℝ} {M η A K θ : ℝ} {i j : ℕ}
    {χ W V : E3 → ℝ} {φ : ℝ → ℝ} {P : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hj : 0 < j) (hf : ContDiff ℝ ∞ φ)
    (hK : 0 ≤ K) :
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let ψ := bandPsi φ η (bandCutoff (δ (j+1)*M)/1000)
    let T := fun x => χ x^2 * bandMomentDensity S W φ η M δ j x
    let Z := bandZ S V θ
    U ⊆ countDomain S M δ i →
    (∀ x ∈ countDomain S M δ j, 0 < W x) → bandRegular E3 S (countDomain S M δ j) W →
    (∀ x ∈ countDomain S M δ i, 0 < V x) → bandRegular E3 S (countDomain S M δ i) V →
    (∀ x ∈ countDomain S M δ i, d x * ‖Z x‖ ≤ A) →
    ContinuousOn χ U → ContinuousOn P U → (∀ x ∈ U, ‖P x‖ ≤ K) →
    IntegrableOn T U radialMeasure →
      IntegrableOn (fun x => χ x^2*W x*ψ (d x)*P x (Z x) (Z x)) U radialMeasure := by
  intro U d ψ T Z hsub hw hr hv hr' hz hχ hP hbound hi
  have hu := count_core_measurable hs hp M δ j
  have hw' := count_core_subset S M δ j
  have hd (x) (hx : x ∈ U) : 0 < d x := lt_trans (exp_pos _) (hx.2.resolve_left hj.ne')
  have hwc := (band_cube_weight_continuous hs hw hr θ).1.mono hw'
  have hzc := (band_cube_weight_continuous hs hv hr' θ).2.mono hsub
  have hψ : ContinuousOn (fun x => ψ (d x)) U :=
    (band_psi_smooth hf η _).continuousOn.comp
      ((initial_radius_continuous hs hp).mono (fun _ hx => hx.1.1)) hd
  have hc : ContinuousOn (fun x => χ x^2*W x*ψ (d x)*P x (Z x) (Z x)) U :=
    (((hχ.pow 2).mul hwc).mul hψ).mul ((hP.clm_apply hzc).clm_apply hzc)
  refine (hi.const_mul (K*A^2)).mono' (hc.aestronglyMeasurable hu) ?_
  filter_upwards [ae_restrict_mem hu] with x hx
  have hd' := hd x hx
  have h₀ : ‖Z x‖ ≤ A/d x := (le_div_iff₀' hd').mpr (hz x (hsub hx))
  have h₁ : ‖P x (Z x) (Z x)‖ ≤ K*(A/d x)^2 := by
    rw [sq,← mul_assoc]
    have h₂ : ‖P x (Z x)‖ ≤ K*(A/d x) :=
      ((P x).le_opNorm _).trans (mul_le_mul (hbound x hx) h₀ (norm_nonneg _) hK)
    exact ((P x (Z x)).le_opNorm _).trans
      (mul_le_mul h₂ h₀ (norm_nonneg _) ((norm_nonneg _).trans h₂))
  have hn := mul_nonneg (mul_nonneg (sq_nonneg (χ x)) (hw x (hw' hx)).le)
    (show 0 ≤ ψ (d x) from (exp_pos _).le)
  rw [norm_mul,Real.norm_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left h₁ hn).trans_eq ?_
  change _ = K*A^2*(χ x^2*(W x*d x^(-2:ℝ)*ψ (d x)))
  rw [rpow_neg hd'.le,rpow_two]
  ring

theorem band_moment_z_height {S : Set E3} {δ : ℕ → ℝ} {M η A Q : ℝ} {j : ℕ}
    {χ W q : E3 → ℝ} {φ : ℝ → ℝ} {F : Finset ℕ} {u s : ℕ → E3 → ℝ}
    (hf : ContDiff ℝ ∞ φ) (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hA : 0 < A) (hj : 0 < j) (hQ : 0 ≤ Q) :
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let ψ := bandPsi φ η (bandCutoff (δ (j+1)*M)/1000)
    let G := fun n x => u n x^2*W x*ψ (s n x)*q x
    let Y := fun x => exp (A*η) * (∑ n ∈ F, G n x)
    (∀ x ∈ U, 0 < W x) → (∀ x ∈ U, 0 ≤ q x) →
    (∀ x ∈ U, χ x^2 = ∑ n ∈ F, u n x^2) →
    (∀ x ∈ U, ∀ n ∈ F, u n x ≠ 0 → 0 < s n x ∧ |log (d x) - log (s n x)| ≤ A) →
    (∀ n ∈ F, IntegrableOn (G n) U radialMeasure) →
    (∑ n ∈ F, ∫ x in U, G n x ∂radialMeasure) ≤ Q →
      IntegrableOn Y U radialMeasure ∧
      (∀ x ∈ U, χ x^2*W x*ψ (d x)*q x ≤ Y x) ∧
      √(∫ x in U, Y x ∂radialMeasure) ≤ exp (A*η)*√Q := by
  intro U d ψ G Y hw hq hpart hscale hi hbound
  refine ⟨(integrable_finsetSum F hi).const_mul _,?_,?_⟩
  · intro x hx
    unfold Y
    rw [hpart x hx,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro n hn
    by_cases h : u n x = 0
    · simp [G,h]
    have hd : 0 < d x := lt_trans (exp_pos _) (hx.2.resolve_left hj.ne')
    obtain ⟨hs,hlog⟩ := hscale x hx n hn h
    have hh := band_psi_log_ratio hf hm hl hr hη hd hs hlog (bandCutoff (δ (j+1)*M)/1000)
    rw [mul_comm η A] at hh
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (mul_nonneg (sq_nonneg _) (hw x hx).le)) (hq x hx)).trans_eq (by unfold G ψ;ring)
  unfold Y
  rw [integral_const_mul,integral_finsetSum F hi]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt hQ]
  have hL : 1 ≤ exp (A*η) := one_le_exp_iff.mpr (by positivity)
  exact (mul_le_mul_of_nonneg_left hbound (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (by rw [sq];exact le_mul_of_one_le_left (exp_pos _).le hL) hQ)

end RemovableSingularityLean.Weights