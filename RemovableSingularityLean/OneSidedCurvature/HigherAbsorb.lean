/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the logarithmic energy

§4. The logarithmic test controls ηZ. In the stability
test this term is multiplied by one further factor η. Only the leading
integral must be finite for cancellation in the extended reals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory
open scoped ENNReal

local notation "E" => ENNReal.ofReal

/-- Absorb at most half of a finite nonnegative integral. -/
theorem higher_half {X Y : ℝ≥0∞} (hx : X ≠ ⊤) (h : X ≤ E (1 / 2) * X + Y) :
    X ≤ E 2 * Y := by
  have he : E 2 * E (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h' := mul_le_mul_right h (E 2)
  rw [mul_add, ← mul_assoc, he, one_mul, ENNReal.ofReal_ofNat, two_mul] at h'
  rw [ENNReal.ofReal_ofNat]
  exact (ENNReal.add_le_add_iff_left hx).mp h'

/-- The threshold and the coefficient are fixed before the choice
of weighted integrals or their underlying surface. -/
theorem higher_absorb {C Cs D : ℝ} (hC : 0 < C) (hS : 0 < Cs) (hD : 0 < D) :
    ∃ η₀ M : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < M ∧ ∀ {η : ℝ}, 0 < η → η < η₀ →
      ∀ {X Y W Z : ℝ≥0∞}, X ≠ ⊤ →
      X ≤ E (2 * D ^ 2) * W + E (2 * D ^ 2) * Y →
      W ≤ E Cs * (E (η ^ 2) * Z + E 2 * Y) →
      E η * Z ≤ E C * X + E (C * η⁻¹) * Y →
      X ≤ E M * Y := by
  let A := 2 * D ^ 2
  have hA : 0 < A := by unfold A; positivity
  let H := A * Cs * (C + 2) + A
  have hH : 0 < H := by unfold H; positivity
  refine ⟨min 1 (1 / 2 / (A * Cs * C)), 2 * H, by positivity, min_le_left _ _,
    by positivity, ?_⟩
  intro η hη hsmall X Y W Z hx hcomp hstab hlog
  have hη' : A * Cs * (η * C) ≤ 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < A * Cs * C)).mp (lt_min_iff.mp hsmall).2
    linarith only [this]
  have hz : E (η ^ 2) * Z ≤ E (η * C) * X + E C * Y := by
    rw [sq, ENNReal.ofReal_mul hη.le, mul_assoc]
    refine (mul_le_mul_right hlog _).trans_eq ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hη.le,
      ← ENNReal.ofReal_mul hη.le, mul_left_comm η C, mul_inv_cancel₀ hη.ne', mul_one]
  have hw := hstab.trans (mul_le_mul_right (add_le_add_left hz _) _)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  apply higher_half hx
  refine (hcomp.trans (add_le_add_left (mul_le_mul_right hw _) _)).trans ?_
  calc
    _ = E (A * Cs * (η * C)) * X + E H * Y := by
      unfold H A
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hη') _) _

variable {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α}
    {f g w : α → ℝ} {a b d : ℝ}

theorem higher_lintegral_scale (hm : MeasurableSet s) (ha : 0 ≤ a)
    (h : ∀ x ∈ s, f x ≤ a * g x) :
    (∫⁻ x in s, E (f x) ∂μ) ≤ E a * ∫⁻ x in s, E (g x) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hm fun x hx => ?_
  rw [← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal (h x hx)

/-- Only the second summand must be measurable. This lets the first one
carry a weak derivative without any choice of its representative. -/
theorem higher_lintegral_split (hm : MeasurableSet s) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : AEMeasurable g (μ.restrict s))
    (h : ∀ x ∈ s, d * w x ≤ a * f x + b * g x) :
    E d * (∫⁻ x in s, E (w x) ∂μ) ≤
      E a * (∫⁻ x in s, E (f x) ∂μ) + E b * ∫⁻ x in s, E (g x) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ (show AEMeasurable (fun x => E b * E (g x)) (μ.restrict s) from
      aemeasurable_const.mul hg.ennreal_ofReal)]
  refine setLIntegral_mono' hm fun x hx => ?_
  rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  exact (ENNReal.ofReal_le_ofReal (h x hx)).trans ENNReal.ofReal_add_le

end RemovableSingularityLean.OneSidedCurvature
