/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogCompact
import RemovableSingularityLean.OneSidedCurvature.HigherLogPoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Integrating the signed flux term

§4. Cancel the signed integral by the tested divergence
identity before passing to the nonnegative Lebesgue integrals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

local notation "E" => ENNReal.ofReal

private theorem higher_log_integrate {μ : Measure E3} {η B a : ℝ} {w h g F : E3 → ℝ}
    (hη : 0 < η) (hB : 0 < B) (iw : Integrable w μ) (ih : Integrable h μ)
    (ig : Integrable g μ) (iF : Integrable F μ) (hF : (∫ x, F x ∂μ) = 0)
    (hn : ∀ᵐ x ∂μ, 0 ≤ w x ∧ 0 ≤ h x ∧ 0 ≤ g x)
    (hb : ∀ᵐ x ∂μ, η * w x ≤ B * h x + B * η⁻¹ * g x + a * F x) :
    E η * (∫⁻ x, E (w x) ∂μ) ≤
      E B * (∫⁻ x, E (h x) ∂μ) + E (B * η⁻¹) * (∫⁻ x, E (g x) ∂μ) := by
  have hh := ih.const_mul B
  have hg := ig.const_mul (B * η⁻¹)
  have he := iF.const_mul a
  have hi := integral_mono_ae (iw.const_mul η) ((hh.add hg).add he) hb
  rw [integral_add' (hh.add hg) he, integral_add' hh hg, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, hF, mul_zero, add_zero] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal iw (hn.mono fun _ h => h.1),
    ← ofReal_integral_eq_lintegral_ofReal ih (hn.mono fun _ h => h.2.1),
    ← ofReal_integral_eq_lintegral_ofReal ig (hn.mono fun _ h => h.2.2),
    ← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul hB.le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ B * η⁻¹)]
  exact (ENNReal.ofReal_le_ofReal hi).trans ENNReal.ofReal_add_le

/-- A compact version applicable to any local surface measure. The
density f and the flux Y enter the same tested divergence identity. -/
theorem higher_log_compact {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {η : ℝ} {μ : Measure E3} {K : Set E3}
      {V ζ f : E3 → ℝ} {L Y G : E3 → E3},
      0 < η → η < 1 → IsCompact K → μ K < ⊤ →
      ContinuousOn V K → ContinuousOn ζ K → ContinuousOn G K →
      MemLp L 2 (μ.restrict K) → MemLp Y 2 (μ.restrict K) → IntegrableOn f K μ →
      (∀ᵐ x ∂μ.restrict K, 0 ≤ ζ x ∧ 1 ≤ V x ∧
        c * ‖L x‖ ^ 2 - C * V x ^ 2 ≤ ⟪Y x, L x⟫ ∧
        ‖Y x‖ ≤ C * (‖L x‖ + V x) ∧ -C * V x ^ 2 ≤ f x) →
      (∫ x in K, V x ^ η * (ζ x ^ 2 * f x +
        ⟪Y x, (η * ζ x ^ 2) • L x + (2 * ζ x) • G x⟫) ∂μ) = 0 →
      E η * (∫⁻ x in K, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) ≤
        E B * (∫⁻ x in K, E (V x ^ (2 + η) * ζ x ^ 2) ∂μ) +
        E (B * η⁻¹) * (∫⁻ x in K, E (V x ^ η * ‖G x‖ ^ 2) ∂μ) := by
  obtain ⟨B, a, hB, _, hpt⟩ := higher_log_point hc hC
  refine ⟨B, hB, ?_⟩
  intro η μ K V ζ f L Y G hη hη' hk hm hv hz hg hl hy hf ha hb
  obtain ⟨iw, ih, ig, iF⟩ := higher_log_integrable hη hk hm hv hz hg hl hy hf
  refine higher_log_integrate (a := a) hη hB iw ih ig iF hb ?_ ?_
  · filter_upwards [ha] with x hx
    have := zero_lt_one.trans_le hx.2.1
    exact ⟨by positivity, by positivity, by positivity⟩
  · filter_upwards [ha] with x hx
    exact hpt hη hη' hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2

end RemovableSingularityLean.OneSidedCurvature
