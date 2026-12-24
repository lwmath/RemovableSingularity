/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Signed angular integrals from comparisons of both parts

§5. Each positive or negative part has finite integral.
The two sign choices therefore bound both differences of their totals
by the same error.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal Real

local notation "E" => ENNReal.ofReal

theorem flux_signed_parts {Z : Set E3} (hZ : Z.Finite) {g : Z → ℝ → ℝ} {C : ℝ≥0∞}
    (hg : ∀ p, IntervalIntegrable (g p) volume (-π) π)
    (h : ∀ a : ℝ, a = 1 ∨ a = -1 →
      (∑' p : Z, ∫⁻ θ in Ioc (-π) π, E (a * g p θ)) ≤
        (∑' p : Z, ∫⁻ θ in Ioc (-π) π, E (-(a * g p θ))) + C) :
    E |∑' p : Z, ∫ θ in -π..π, g p θ| ≤ C := by
  by_cases hC : C = ⊤
  · exact hC.symm ▸ le_top
  let _ : Fintype Z := hZ.fintype
  let P := fun p : Z => ∫⁻ θ in Ioc (-π) π, E (g p θ)
  let N := fun p : Z => ∫⁻ θ in Ioc (-π) π, E (-g p θ)
  have hp (p) : P p ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm (g p)).trans_lt (hg p).1.hasFiniteIntegral).ne
  have hn (p) : N p ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm (-g p)).trans_lt (hg p).1.neg.hasFiniteIntegral).ne
  have he : (∑' p : Z, ∫ θ in -π..π, g p θ) = (∑ p, P p).toReal - (∑ p, N p).toReal := by
    rw [tsum_fintype, ENNReal.toReal_sum (fun p _ => hp p),
      ENNReal.toReal_sum (fun p _ => hn p), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hg p).1
  have h₁ : ∑ p, P p ≤ (∑ p, N p) + C := by
    simpa only [one_mul, tsum_fintype] using h 1 (Or.inl rfl)
  have h₂ : ∑ p, N p ≤ (∑ p, P p) + C := by
    simpa only [neg_one_mul, neg_neg, tsum_fintype] using h (-1) (Or.inr rfl)
  have hd {x y : ℝ≥0∞} (hxy : x ≤ y + C) (hy : y ≠ ⊤) : x.toReal - y.toReal ≤ C.toReal := by
    have hu := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy,hC⟩) hxy
    rw [ENNReal.toReal_add hy hC, add_comm] at hu
    exact sub_le_iff_le_add.mpr hu
  rw [ENNReal.ofReal_le_iff_le_toReal hC, he, abs_le, neg_le, neg_sub]
  exact ⟨hd h₂ (ENNReal.sum_ne_top.mpr fun p _ => hp p),
    hd h₁ (ENNReal.sum_ne_top.mpr fun p _ => hn p)⟩

end RemovableSingularityLean.IntrinsicFlux
