/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogBound
public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.Foundations.Extension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Logarithmic energy from the tested divergence identity

§4. Here f is the divergence density of Y, and L represents
the weak gradient of log V. The input identity is the integration by
parts formula for V^η ζ². Its justification by weak approximation is a
separate step. All size and integrability hypotheses are local to the
support of the chosen test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal

/-- The first energy inequality for the same measure, weight and test
that occur in the higher integrability argument. -/
theorem higher_log_test {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {η : ℝ} {S U : Set E3} {V ζ f : E3 → ℝ} {L Y : E3 → E3},
      let μ := surfaceMeasure E3
      let K := S ∩ tsupport ζ
      let G := gapBaseGradient S ζ
      0 < η → η < 1 → embedded_surface S → proper_in S U →
      ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U → (∀ x, 0 ≤ ζ x) →
      μ K < ⊤ → ContinuousOn V K → MemLp L 2 (μ.restrict K) → MemLp Y 2 (μ.restrict K) →
      IntegrableOn f K μ →
      (∀ᵐ x ∂μ.restrict K, 1 ≤ V x ∧ c * ‖L x‖ ^ 2 - C * V x ^ 2 ≤ ⟪Y x, L x⟫ ∧
        ‖Y x‖ ≤ C * (‖L x‖ + V x) ∧ -C * V x ^ 2 ≤ f x) →
      (∫ x in S ∩ U, V x ^ η * (ζ x ^ 2 * f x +
        ⟪Y x, (η * ζ x ^ 2) • L x + (2 * ζ x) • G x⟫) ∂μ) = 0 →
      E η * (∫⁻ x in S ∩ U, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) ≤
        E B * (∫⁻ x in S ∩ U, E (V x ^ (2 + η) * ζ x ^ 2) ∂μ) +
        E (B * η⁻¹) * (∫⁻ x in S ∩ U, E (V x ^ η * ‖G x‖ ^ 2) ∂μ) := by
  obtain ⟨B, hB, hbound⟩ := higher_log_compact hc hC
  refine ⟨B, hB, ?_⟩
  intro η S U V ζ f L Y μ K G hη hη' hs hp hz hk hU hn hm hv hl hy hf ha hb
  have hcK : IsCompact K := hp.isCompact_inter hk hU
  have hsub : K ⊆ S ∩ U := inter_subset_inter (Subset.refl _) hU
  have he : (μ.restrict (S ∩ U)).restrict (tsupport ζ) = μ.restrict K := by
    rw [Measure.restrict_restrict (isClosed_tsupport ζ).measurableSet]
    exact congrArg μ.restrict (Set.ext fun x => ⟨fun h => ⟨h.2.1, h.1⟩,
      fun h => ⟨h.2, hsub h⟩⟩)
  have hg : ContinuousOn G K := (higher_gradient_continuous hs hz).mono inter_subset_left
  have hi : (∫ x in K, V x ^ η * (ζ x ^ 2 * f x +
      ⟪Y x, (η * ζ x ^ 2) • L x + (2 * ζ x) • G x⟫) ∂μ) = 0 := by
    rw [← he, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hb
    · intro x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hw := hbound hη hη' hcK hm hv hz.continuous.continuousOn hg hl hy hf
    (ha.mono fun x h => ⟨hn x, h⟩) hi
  have hleft : Function.support (fun x => E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2)) ⊆
      tsupport ζ := by
    intro x h
    by_contra hx
    exact h (by simp [image_eq_zero_of_notMem_tsupport hx])
  rw [← setLIntegral_eq_of_support_subset hleft, he]
  exact hw.trans (add_le_add (mul_le_mul_right (lintegral_mono_set hsub) _)
    (mul_le_mul_right (lintegral_mono_set hsub) _))

end RemovableSingularityLean.OneSidedCurvature
