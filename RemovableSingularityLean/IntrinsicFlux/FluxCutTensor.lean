/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusCut
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor bound for the cutoff radius

The inner half of the segment has zero cutoff and zero cutoff derivative.
On the outer half the bound on the unmodified tensor applies, and the
derivative of the cutoff costs a factor of at most two since `s ≤ 2*l`.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set

theorem flux_cut_tensor {G : E3 → E3 → ℝ} {S : Set E3} {x e R R₀ : E3}
    {s l t a b C M L : ℝ} (hl : 0 < l) (ht : t ∈ Ioc 0 l) (hs : s = l+t)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hd : ∀ r : ℝ, |deriv fluxRadiusCut r| ≤ L) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (he : ‖fluxIntrinsicTensor G S x e‖ ≤ M) (hu : ‖e‖ = 1)
    (houter : l/2 < t → ‖fluxIntrinsicTensor G S x R₀ - (a/s) • e‖ ≤ C/s)
    (hR : R = fluxRadiusCut (t/l) • R₀ +
      ((1-fluxRadiusCut (t/l))/s + deriv fluxRadiusCut (t/l) / l * b) • e) :
    ‖fluxIntrinsicTensor G S x R‖ ≤ (C+M+(1+2*L*M)*M)/s := by
  let χ := fluxRadiusCut (t/l)
  let d := deriv fluxRadiusCut (t/l)
  have hχ : χ ∈ Icc (0 : ℝ) 1 := flux_radius_cut.2.1 _
  have hs' : 0 < s := hs.symm ▸ add_pos hl ht.1
  have hsl : s ≤ 2*l := by linarith only [hs,ht.2]
  have hpair : ‖χ • fluxIntrinsicTensor G S x R₀‖ ≤ (C+M)/s ∧ |d/l*b| ≤ 2*L*M/s := by
    rcases le_or_gt t (l/2) with h | h
    · have htl : t/l ≤ 1/2 := (div_le_iff₀ hl).mpr (by linarith only [h])
      have h₀ : χ = 0 := flux_radius_cut.2.2.1 _ htl
      have h₁ : d = 0 := flux_radius_cut_deriv htl
      rw [h₀, h₁, zero_smul, norm_zero, zero_div, zero_mul, abs_zero]
      constructor <;> positivity
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ.1, add_div]
      refine (mul_le_of_le_one_left (norm_nonneg _) hχ.2).trans ?_
      refine (norm_le_norm_sub_add _ ((a/s) • e)).trans (add_le_add (houter h) ?_)
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hs']
      exact div_le_div_of_nonneg_right ha hs'.le
    rw [abs_mul, abs_div, abs_of_pos hl, div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right (mul_le_mul (hd _) hb (abs_nonneg _) hL) hl.le).trans ?_
    rw [div_le_div_iff₀ hl hs']
    exact (mul_le_mul_of_nonneg_left hsl (mul_nonneg hL hM)).trans_eq (by ring)
  have hw : |(1-χ)/s + d/l*b| ≤ (1+2*L*M)/s := by
    rw [add_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ hpair.2)
    rw [abs_div, abs_of_pos hs', abs_of_nonneg (sub_nonneg.mpr hχ.2)]
    exact div_le_div_of_nonneg_right (sub_le_self _ hχ.1) hs'.le
  have hlin : fluxIntrinsicTensor G S x R = χ • fluxIntrinsicTensor G S x R₀ +
      ((1-χ)/s + d/l*b) • fluxIntrinsicTensor G S x e := by
    simp only [hR, χ, d, fluxIntrinsicTensor, fluxTensor, map_add, map_smul]
  rw [hlin, add_div (C+M)]
  refine (norm_add_le _ _).trans (add_le_add hpair.1 ?_)
  rw [norm_smul, Real.norm_eq_abs, ← div_mul_eq_mul_div]
  exact mul_le_mul hw he (norm_nonneg _) (by positivity)

end RemovableSingularityLean.IntrinsicFlux
