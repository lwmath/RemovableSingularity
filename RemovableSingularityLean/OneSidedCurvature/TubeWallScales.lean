/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Positivity

/-!
# The eighth-root radius and initial wall mass

§4. Choose the cutoff for the height parameter before
taking the eighth root. Positivity of the height bounds the initial
weighted mass by the area times the maximum regularized weight.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal
local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem tube_wall_scales {M H ε b : ℝ} (hM : 1 ≤ M) (hH : 0 < H) (hε : 0 < ε) (hb : 0 < b) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∀ {τ : ℝ}, τ ∈ Ioc (0 : ℝ) t →
      ∃ ρ ∈ Ioc (0 : ℝ) ε, ρ ^ 8 = τ ∧ τ ^ (-b) ≤ ρ ^ (-(8 * b)) ∧ M * ρ ^ 2 ≤ H ∧ τ ≤ H := by
  let R := min ε (min 1 (H / M))
  have hm := zero_lt_one.trans_le hM
  have hR : 0 < R := lt_min hε (lt_min zero_lt_one (div_pos hH hm))
  refine ⟨min 1 (min H (R ^ 8)),⟨by positivity,min_le_left _ _⟩,?_⟩
  intro τ hτ
  obtain ⟨hτH,hτR⟩ := le_min_iff.mp (hτ.2.trans (min_le_right _ _))
  let ρ := τ ^ ((8 : ℝ)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hτ.1 _
  have he : ρ ^ 8 = τ := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hτ.1.le (by decide : 8 ≠ 0)
  have hρR : ρ ≤ R := le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) hR.le (he.trans_le hτR)
  obtain ⟨hr,h₁,h₂⟩ := (show ρ ≤ ε ∧ ρ ≤ 1 ∧ ρ ≤ H / M by
    simpa only [R,le_min_iff] using hρR)
  refine ⟨ρ,⟨hρ,hr⟩,he,?_,?_,hτH⟩
  · rw [← mul_neg,show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,Real.rpow_natCast_mul hρ.le]
    exact Real.rpow_le_rpow_of_nonpos (pow_pos hρ _) he.le (neg_nonpos.mpr hb.le)
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hρ.le h₁) hm.le).trans
    ((le_div_iff₀' hm).mp h₂)

theorem tube_wall_initial {S : Set E3} {h : E3 → ℝ} {τ b p : ℝ} (ht : 0 < τ) (hp : 0 < p)
    (hpos : ∀ x ∈ S, 0 < h x) (hμ : μ S ≤ E (τ ^ (-b))) :
    (∫⁻ x in S, E ((h x + τ) ^ (-p)) ∂μ) ≤ E (τ ^ (-p)) * E (τ ^ (-b)) := by
  calc
    _ ≤ ∫⁻ _ in S, E (τ ^ (-p)) ∂μ := by
      refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
      exact Real.rpow_le_rpow_of_nonpos ht (le_add_of_nonneg_left (hpos x hx).le)
        (neg_nonpos.mpr hp.le)
    _ = _ * μ S := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul_right hμ _

end RemovableSingularityLean.OneSidedCurvature
