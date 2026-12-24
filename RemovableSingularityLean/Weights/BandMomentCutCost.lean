/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCutProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# The cost of the quadratic partition on the surface

§7. The derivative of the partition costs a
constant times the mass with cutoff. The other term uses the end
and small-radius strips from the step estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter Metric MeasureTheory LocalGeometry OneSidedCurvature
open scoped ContDiff Topology RealInnerProductSpace

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

private theorem band_cut_pair (a b : ℝ) (X Y : E3) (hX : ‖X‖ ≤ 1) :
    ‖a • X + b • Y‖^2 ≤ 2*a^2 + 2*b^2*‖Y‖^2 := by
  have hh := norm_add_le (a • X) (b • Y)
  rw [norm_smul,norm_smul] at hh
  have h := hh.trans (add_le_add_left (mul_le_of_le_one_right (norm_nonneg _) hX) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((add_sq_le ..).trans_eq ?_)
  rw [mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem band_moment_cut_cost {S : Set E3} {a b p : ℝ → ℝ} {M L B H : ℝ} {N : ℕ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : ContDiff ℝ 1 p)
    (hL : 0 < L) (hH : 2 ≤ H) {x : E3} (hx : x ∈ S)
    (hd : DifferentiableWithinAt ℝ (relativeCurvatureRadius S) S x)
    (hpos : 0 < relativeCurvatureRadius S x) :
    let r := logRadius x
    let d := relativeCurvatureRadius S x
    let χ := fun y => a (logRadius y) * b (relativeCurvatureRadius S y)
    let u := fun n => r-initialScale n
    let v := fun n y => p (logRadius y - initialScale n) * χ y
    let E := {z ∈ S | M/4 ≤ |logRadius z - M|}
    let F := {z ∈ S | relativeCurvatureRadius S z ≤ H*L}
    a r ∈ Icc (0:ℝ) 1 → |deriv a r| ≤ 4 → (|r-M| < M/4 → deriv a r = 0) →
    b d ∈ Icc (0:ℝ) 1 → |deriv b d| ≤ 4/L → (2*L < d → deriv b d = 0) →
    (∑ n ∈ Finset.range N, p (u n)^2) = 1 →
    (∑ n ∈ Finset.range N, deriv p (u n)^2) ≤ B →
    (∀ n, ‖x‖ • gapBaseGradient S (v n) x =
      (deriv p (u n)*χ x) • (-bandR S x) + p (u n) • (‖x‖ • gapBaseGradient S χ x)) ∧
    (∑ n ∈ Finset.range N, ‖‖x‖ • gapBaseGradient S (v n) x‖^2) ≤
      2*B*χ x^2 + 1024*(E.indicator (fun _ => 1) x + F.indicator (fun _ => d^(-2:ℝ)) x) := by
  intro r d χ u v E F ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ hsum hsum'
  let X := -bandR S x
  let Y := ‖x‖ • gapBaseGradient S (relativeCurvatureRadius S) x
  let Z := ‖x‖ • gapBaseGradient S χ x
  have hz : Z = (deriv a r*b d) • X + (a r*deriv b d) • Y := by
    rw [show Z = _ from ((band_moment_cut_product hs hp ha hb).2 x hx hd).2]
    unfold X Y r d
    rw [add_comm,smul_smul,smul_smul,mul_comm (deriv a _)]
  have heq (n : ℕ) : ‖x‖ • gapBaseGradient S (v n) x =
      (deriv p (u n)*χ x) • X + p (u n) • Z := by
    let q := fun t => p (t-initialScale n)*a t
    have hq : ContDiff ℝ 1 q := (hc.comp (contDiff_id.sub contDiff_const)).mul ha
    have h₀ : v n = fun y => q (logRadius y)*b (relativeCurvatureRadius S y) := by
      funext y
      simp only [v,q,χ,mul_assoc]
    have h₁ := (hc.differentiable one_ne_zero (u n)).hasDerivAt.comp r
      ((hasDerivAt_id' r).sub_const (initialScale n))
    have h₂ : deriv q r = deriv p (u n)*a r + p (u n)*deriv a r := by
      rw [show q = (fun t => p (t-initialScale n)) * a by funext t; rfl]
      simpa only [u,Function.comp_def,mul_one] using
        (h₁.mul (ha.differentiable one_ne_zero r).hasDerivAt).deriv
    rw [h₀,((band_moment_cut_product hs hp hq hb).2 x hx hd).2,hz]
    change q r • (deriv b d • Y) + b d • (deriv q r • X) = _
    rw [h₂]
    change (p (u n)*a r) • _ + _ = (deriv p (u n)*(a r*b d)) • X + _
    module
  have hX : ‖X‖ ≤ 1 := by
    rw [show X = -bandR S x from rfl,norm_neg]
    exact initial_radial_le hs hx (hp.1 hx).2
  have hY : ‖Y‖ ≤ 2 := initial_radius_gradient hs hp hx
  have hA : (deriv a r*b d)^2 ≤ 16 * E.indicator (fun _ => 1) x := by
    by_cases h : x ∈ E
    · rw [indicator_of_mem h,mul_one]
      have h' : |deriv a r*b d| ≤ 4 := by
        rw [abs_mul,abs_of_nonneg hb₀.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hb₀.2).trans ha₁
      simpa only [sq_abs,show (4:ℝ)^2 = 16 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h' 2
    have he := ha₂ (lt_of_not_ge fun h' => h ⟨hx,h'⟩)
    simp [he,h]
  have hD : (a r*deriv b d)^2*‖Y‖^2 ≤ 256 * F.indicator (fun _ => d^(-2:ℝ)) x := by
    by_cases h : d ≤ 2*L
    · have h' : |a r*deriv b d| ≤ 8/d := by
        rw [abs_mul,abs_of_nonneg ha₀.1]
        exact ((mul_le_of_le_one_left (abs_nonneg _) ha₀.2).trans hb₁).trans
          ((div_le_div_iff₀ hL hpos).mpr (by linarith only [h]))
      rw [indicator_of_mem (show x ∈ F from ⟨hx,h.trans (mul_le_mul_of_nonneg_right hH hL.le)⟩),
        rpow_neg hpos.le,rpow_two]
      have h₀ := pow_le_pow_left₀ (abs_nonneg _) h' 2
      rw [sq_abs] at h₀
      refine (mul_le_mul h₀ (pow_le_pow_left₀ (norm_nonneg _) hY 2)
        (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
      rw [div_pow,div_eq_mul_inv]
      ring
    rw [hb₂ (lt_of_not_ge h),mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => rpow_nonneg hpos.le _) _)
  refine ⟨heq,?_⟩
  have hz' := band_cut_pair (deriv a r*b d) (a r*deriv b d) X Y hX
  rw [← hz] at hz'
  have hu := Finset.sum_le_sum (s := Finset.range N) fun n _ =>
    band_cut_pair (deriv p (u n)*χ x) (p (u n)) X Z hX
  simp only [← heq,mul_pow,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,hsum] at hu
  refine hu.trans ?_
  have hE : 0 ≤ E.indicator (fun _ => (1:ℝ)) x := indicator_nonneg (fun _ _ => zero_le_one) _
  linarith only [hA,hD,hz',hE,mul_le_mul_of_nonneg_right hsum' (sq_nonneg (χ x))]

end RemovableSingularityLean.Weights
