/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherTestDensity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness of the signed divergence on overlapping patches

§4. At exponent zero the local equation determines the
density from the rotated angular flux alone. The projected derivative
vanishes outside the support of the ambient test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory Set LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

@[expose] def higherLocalTest (S O : Set E3) (V f : E3 → ℝ) (L Y : E3 → E3) (η : ℝ) : Prop :=
  ∀ ψ : E3 → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ O →
    IntegrableOn (higherTestDensity S V f L Y η ψ) S μ ∧
    (∫ x in S, higherTestDensity S V f L Y η ψ x ∂μ) = 0

variable {S O : Set E3} {V f g : E3 → ℝ} {L Y M Z : E3 → E3}

theorem higherLocalTest.mono {O' : Set E3} {η : ℝ} (h : higherLocalTest S O V f L Y η)
    (hsub : O' ⊆ O) : higherLocalTest S O' V f L Y η :=
  fun ψ hc ht => h ψ hc (ht.trans hsub)

theorem higherLocalTest.congr {η : ℝ} (h : higherLocalTest S O V f L Y η) (ho : IsOpen O)
    (he : ∀ᵐ x ∂(μ).restrict (S ∩ O), L x = M x ∧ Y x = Z x ∧ f x = g x) :
    higherLocalTest S O V g M Z η := by
  intro ψ hc ht
  obtain ⟨hi,hz⟩ := h ψ hc ht
  rw [inter_comm, ← Measure.restrict_restrict ho.measurableSet,
    ae_restrict_iff' ho.measurableSet] at he
  have heq : higherTestDensity S V f L Y η ψ =ᵐ[(μ).restrict S]
      higherTestDensity S V g M Z η ψ := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ O
    · obtain ⟨hl,hy,hf⟩ := hx h
      rw [higherTestDensity,higherTestDensity,hl,hy,hf]
    · have h' : x ∉ tsupport ψ := mt (@ht x) h
      rw [higher_test_vanish h',higher_test_vanish h']
  exact ⟨hi.congr heq, (integral_congr_ae heq.symm).trans hz⟩

theorem higher_div_unique (ho : IsOpen O)
    (hf : IntegrableOn f (S ∩ O) μ) (hg : IntegrableOn g (S ∩ O) μ)
    (h : higherLocalTest S O V f L Y 0) (h' : higherLocalTest S O V g M Z 0)
    (he : ∀ᵐ x ∂(μ).restrict (S ∩ O), Y x = Z x) :
    ∀ᵐ x ∂(μ).restrict (S ∩ O), f x = g x := by
  have hi : IntegrableOn (fun x => f x - g x) O ((μ).restrict S) := by
    rw [IntegrableOn, Measure.restrict_restrict ho.measurableSet, inter_comm]
    exact hf.sub hg
  rw [inter_comm, ← Measure.restrict_restrict ho.measurableSet,
    ae_restrict_iff' ho.measurableSet] at he ⊢
  refine (ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn ?_).mono
    fun _ hx hx' => sub_eq_zero.mp (hx hx')
  intro ψ hc _ ht
  obtain ⟨hi₁,h₁⟩ := h ψ (hc.of_le (by simp)) ht
  obtain ⟨hi₂,h₂⟩ := h' ψ (hc.of_le (by simp)) ht
  have hz := integral_sub hi₁.integrable hi₂.integrable
  rw [h₁,h₂,sub_zero] at hz
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [he] with x hx
  by_cases hu : x ∈ O
  · simp [higherTestDensity, hx hu, mul_sub]
  · have h' : x ∉ tsupport ψ := mt (@ht x) hu
    rw [higher_test_vanish h',higher_test_vanish h',image_eq_zero_of_notMem_tsupport h',
      zero_smul,sub_zero]

end RemovableSingularityLean.OneSidedCurvature
