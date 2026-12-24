/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the sheet separation equation

Analytic steps of `gaplemma`, §2. The weak equation for the chosen
test, its admissibility, and the geometric coefficient estimates are upstream.
The integrated estimate uses the base measure on the entire comparison domain.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory
open scoped RealInnerProductSpace

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integrand in §2 on the positive sheets, after writing
`∇h = h Z`, `ψ = φ²/h` and `∇ψ = (2φ ∇φ - φ² Z)/h`. Here `d = ∇φ`. -/
@[expose] noncomputable def logGapTest (P : E →ₗ[ℝ] E) (B : E) (c h φ : ℝ) (Z d : E) : ℝ :=
  ⟪P (h • Z) + h • B, h⁻¹ • ((2 * φ) • d - φ ^ 2 • Z)⟫ +
    (⟪B, h • Z⟫ + c * h) * (φ ^ 2 / h)

/-- §2. Both occurrences of the mixed coefficient give the same
pairing against `Z`, with opposite signs. -/
theorem logGapTest_eq (P : E →ₗ[ℝ] E) (B : E) (c h φ : ℝ) (Z d : E) (hh : 0 < h) :
    logGapTest P B c h φ Z d =
      2 * φ * ⟪P Z + B, d⟫ + c * φ ^ 2 - φ ^ 2 * ⟪P Z, Z⟫ := by
  simp only [logGapTest, map_smul, inner_add_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

private theorem principal_cross_le {P : E →ₗ[ℝ] E} (hs : P.IsSymmetric)
    {m L : ℝ} (hm : 0 < m)
    (hP : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪P v, v⟫ ∧ ⟪P v, v⟫ ≤ L * ‖v‖ ^ 2)
    (φ : ℝ) (Z d : E) :
    2 * φ * ⟪P Z, d⟫ ≤ φ ^ 2 * ⟪P Z, Z⟫ / 2 + 2 * L * ‖d‖ ^ 2 := by
  have hn := (mul_nonneg hm.le (sq_nonneg _)).trans ((hP (φ • Z - (2 : ℝ) • d)).1)
  have he : ⟪P d, Z⟫ = ⟪P Z, d⟫ := (hs d Z).trans (real_inner_comm _ _)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, he] at hn
  linarith only [hn, (hP d).2]

private theorem mixed_cross_le {L a : ℝ} {B : E} (hB : ‖B‖ ≤ L * (1 + a))
    (φ : ℝ) (d : E) :
    2 * φ * ⟪B, d⟫ ≤ ‖d‖ ^ 2 + 2 * L ^ 2 * (1 + a ^ 2) * φ ^ 2 := by
  have hn := real_inner_self_nonneg (x := φ • B - d)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm B d, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hn
  have hb : ‖B‖ ^ 2 ≤ 2 * L ^ 2 * (1 + a ^ 2) := by
    calc
      _ ≤ (L * (1 + a)) ^ 2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hB)).2 hB
      _ = L ^ 2 * (1 + a) ^ 2 := mul_pow _ _ _
      _ ≤ L ^ 2 * (2 * (1 + a ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (1 - a)]) (sq_nonneg _)
      _ = _ := by ring
  linarith only [hn, mul_le_mul_of_nonneg_right hb (sq_nonneg φ)]

/-- Pointwise absorption for §2. The weak integrand is kept intact
so only its integral, and not that of each summand, will be needed. -/
theorem logGapTest_le {P : E →ₗ[ℝ] E} {B : E} {c h m L a : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hs : P.IsSymmetric)
    (hP : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪P v, v⟫ ∧ ⟪P v, v⟫ ≤ L * ‖v‖ ^ 2)
    (hB : ‖B‖ ≤ L * (1 + a)) (hc : c ≤ L * (1 + a ^ 2)) (φ : ℝ) (Z d : E) :
    logGapTest P B c h φ Z d + m / 2 * (φ ^ 2 * ‖Z‖ ^ 2) ≤
      max (2 * L + 1) (2 * L ^ 2 + L) * (‖d‖ ^ 2 + (1 + a ^ 2) * φ ^ 2) := by
  rw [logGapTest_eq _ _ _ _ _ _ _ hh, inner_add_left]
  calc
    _ ≤ (2 * L + 1) * ‖d‖ ^ 2 + (2 * L ^ 2 + L) * ((1 + a ^ 2) * φ ^ 2) := by
      linarith only [principal_cross_le hs hm hP φ Z d, mixed_cross_le hB φ d,
        mul_le_mul_of_nonneg_left (hP Z).1 (sq_nonneg φ),
        mul_le_mul_of_nonneg_right hc (sq_nonneg φ)]
    _ ≤ _ := by
      rw [mul_add (max _ _)]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Pointwise

/-- §2, given the tested equation on the positive locus `s` and
the bounds of §2. The fibers may be different tangent planes.
The logarithmic field vanishes off `s`, but the cutoff energy is integrated
over the full domain. No positive lower bound for the height is needed. -/
theorem integral_logGap_le_of_test {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {P : ∀ x, E x →ₗ[ℝ] E x} {B Z d : ∀ x, E x} {c h a φ : X → ℝ}
    {s : Set X} {m L : ℝ} (hm : 0 < m) (hL : 0 ≤ L) (hs : MeasurableSet s)
    (hzero : ∀ᵐ x ∂μ, x ∉ s → Z x = 0)
    (hcoeff : ∀ᵐ x ∂μ.restrict s, 0 < h x ∧ (P x).IsSymmetric ∧
      (∀ v, m * ‖v‖ ^ 2 ≤ ⟪P x v, v⟫ ∧ ⟪P x v, v⟫ ≤ L * ‖v‖ ^ 2) ∧
      ‖B x‖ ≤ L * (1 + a x) ∧ c x ≤ L * (1 + a x ^ 2))
    (htest : IntegrableOn (fun x => logGapTest (P x) (B x) (c x) (h x) (φ x) (Z x) (d x)) s μ)
    (hweak : (∫ x in s, logGapTest (P x) (B x) (c x) (h x) (φ x) (Z x) (d x) ∂μ) = 0)
    (hmeas : AEStronglyMeasurable (fun x => φ x ^ 2 * ‖Z x‖ ^ 2) μ)
    (hen : Integrable (fun x => ‖d x‖ ^ 2 + (1 + a x ^ 2) * φ x ^ 2) μ) :
    Integrable (fun x => φ x ^ 2 * ‖Z x‖ ^ 2) μ ∧
    (∫ x, φ x ^ 2 * ‖Z x‖ ^ 2 ∂μ) ≤
      max (2 * L + 1) (2 * L ^ 2 + L) / (m / 2) *
        ∫ x, ‖d x‖ ^ 2 + (1 + a x ^ 2) * φ x ^ 2 ∂μ := by
  let W := fun x => logGapTest (P x) (B x) (c x) (h x) (φ x) (Z x) (d x)
  let F := fun x => φ x ^ 2 * ‖Z x‖ ^ 2
  let G := fun x => ‖d x‖ ^ 2 + (1 + a x ^ 2) * φ x ^ 2
  let K := max (2 * L + 1) (2 * L ^ 2 + L)
  have hm' : 0 < m / 2 := half_pos hm
  have hW : Integrable (s.indicator W) μ := (integrable_indicator_iff hs).2 htest
  have hbound : ∀ᵐ x ∂μ, m / 2 * F x ≤ K * G x - s.indicator W x := by
    filter_upwards [hzero, (ae_restrict_iff' hs).1 hcoeff] with x hz hx
    by_cases hxs : x ∈ s
    · obtain ⟨hh, hsym, hP, hB, hc⟩ := hx hxs
      rw [Set.indicator_of_mem hxs, le_sub_iff_add_le, add_comm]
      exact logGapTest_le hm hh hsym hP hB hc (φ x) (Z x) (d x)
    · rw [Set.indicator_of_notMem hxs, sub_zero]
      simp only [F, hz hxs, norm_zero, pow_two, mul_zero]
      unfold K G
      positivity
  have hscaled : Integrable (fun x => m / 2 * F x) μ := by
    refine ((hen.const_mul K).sub hW).mono' (hmeas.const_mul _) ?_
    filter_upwards [hbound] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ m / 2 * F x by unfold F; positivity)]
    exact hx
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hm'.ne') F).1 hscaled, ?_⟩
  have hle := integral_mono_ae hscaled ((hen.const_mul K).sub hW) hbound
  have hvanish : (∫ x in s, W x ∂μ) = 0 := hweak
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (hen.const_mul K) hW, integral_indicator hs, hvanish, sub_zero,
    integral_const_mul, integral_const_mul] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ hm', mul_comm _ (m / 2)]
  exact hle

end RemovableSingularityLean.LocalGeometry
