/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWeakDiv
public import RemovableSingularityLean.OneSidedCurvature.TubeLowYoung
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral form of the height test

§4. A test of the form ζ² q(h) has derivative in the
height variable equal to -ζ² r(h). Use the weak identity on its active
region A and pass to the limit in the nonnegative slope factor.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry FiniteGenus RemovalCriteria Metric
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

variable {S A U : Set E3} {ζ h f d : E3 → ℝ} {W : E3 → E3}
    {c C s : ℝ} {q r : ℝ → ℝ}

private theorem tube_low_test {x : E3} (hz : DifferentiableAt ℝ ζ x)
    (hh : DifferentiableAt ℝ h x) (hq : HasDerivAt q (-r (h x)) (h x)) (v : E3) :
    fderiv ℝ (fun y => ζ y ^ 2 * q (h y)) x v =
      2 * ζ x * fderiv ℝ ζ x v * q (h x) - ζ x ^ 2 * r (h x) * fderiv ℝ h x v := by
  have ha := hq.comp_hasFDerivAt x hh.hasFDerivAt
  have hb := ((hz.hasFDerivAt.mul hz.hasFDerivAt).mul ha).fderiv
  simp only [sq, ← Function.comp_apply (f := q) (g := h)]
  change fderiv ℝ (ζ * ζ * (q ∘ h)) x v = _
  rw [hb]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

theorem tube_low_step (hm : MeasurableSet S) (hA : MeasurableSet A) (ha : A ⊆ S)
    (hu : S ⊆ U) (hh : ∀ x ∈ U, ContDiffAt ℝ 1 h x)
    (hz : ContDiff ℝ 1 ζ) (hk : HasCompactSupport ζ) (ht : tsupport ζ ⊆ U)
    (hq : ContDiff ℝ 1 q) (hr : ∀ t, HasDerivAt q (-r t) t)
    (hoff : ∀ x ∈ S, x ∉ A → q (h x) = 0 ∧ r (h x) = 0)
    (hon : ∀ x ∈ A, 0 ≤ r (h x) ∧ r (h x) ≤ 1 ∧ |q (h x)| ≤ s * r (h x))
    (hc : 0 < c) (hC : 0 < C) (hs : 0 ≤ s)
    (hb : ∀ x ∈ A, 0 ≤ f x ∧ |d x| ≤ C * (f x + s) ∧
      |fderiv ℝ ζ x (W x)| ≤ C * f x * ‖gapBaseGradient S ζ x‖ ∧
      c * f x ^ 2 ≤ fderiv ℝ h x (W x))
    (hw : ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      IntegrableOn (fun x => φ x * d x + fderiv ℝ φ x (W x)) S μ ∧
      (∫ x in S, φ x * d x + fderiv ℝ φ x (W x) ∂μ) = 0)
    (hi : IntegrableOn (fun x => r (h x) * (ζ x ^ 2 * f x ^ 2)) A μ)
    (hj : IntegrableOn (fun x => ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2) A μ) :
    c / 2 * (∫ x in A, r (h x) * (ζ x ^ 2 * f x ^ 2) ∂μ) ≤
      (C + 4 * C ^ 2 / c) * s ^ 2 * ∫ x in A, ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ := by
  let φ := fun x => ζ x ^ 2 * q (h x)
  have ht' : tsupport φ ⊆ tsupport ζ := by
    refine closure_mono fun x hx he => hx ?_
    simp [φ, show ζ x = 0 from he]
  have hc' : ContDiff ℝ 1 φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hz.contDiffAt.pow 2).mul (hq.contDiffAt.comp x (hh x hx))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (ht (ht' h))))
  obtain ⟨hint,hzero⟩ := hw φ hc'
    (hk.isCompact.of_isClosed_subset (isClosed_tsupport _) ht') (ht'.trans ht)
  let D := fun x => φ x * d x + fderiv ℝ φ x (W x)
  have he (x) (hx : x ∈ S) := tube_low_test (hz.differentiable one_ne_zero x)
    ((hh x (hu hx)).differentiableAt one_ne_zero) (hr (h x)) (W x)
  have hd : (∫ x in A, D x ∂μ) = 0 := by
    rw [← inter_eq_self_of_subset_right ha, ← setIntegral_indicator hA]
    refine Eq.trans (setIntegral_congr_fun hm ?_) hzero
    intro x hx
    by_cases hx' : x ∈ A
    · exact indicator_of_mem hx' _
    obtain ⟨h₁,h₂⟩ := hoff x hx hx'
    rw [indicator_of_notMem hx' _]
    simp [φ, he x hx, h₁, h₂]
  rw [← integral_const_mul, ← integral_const_mul, ← add_zero (∫ x in A,
    c / 2 * (r (h x) * (ζ x ^ 2 * f x ^ 2)) ∂μ), ← hd,
    ← integral_add (hi.const_mul _) (hint.mono_set ha)]
  refine integral_mono_ae ((hi.const_mul _).add (hint.mono_set ha)) (hj.const_mul _) ?_
  filter_upwards [ae_restrict_mem hA] with x hx
  obtain ⟨hr₁,hr₂,hq'⟩ := hon x hx
  obtain ⟨hf,hd',hv,hu'⟩ := hb x hx
  rw [he x (ha hx), ← mul_assoc (c / 2)]
  exact tube_low_young hc hC hs hr₁ hr₂ hf (norm_nonneg _) hq' hd' hv hu'

end RemovableSingularityLean.OneSidedCurvature
