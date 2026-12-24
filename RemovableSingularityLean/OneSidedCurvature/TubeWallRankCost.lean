/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparing the weighted areas at a fixed rank

§4. The lower height bound on the full piece and the upper
height bound on the compact comparison patch give opposite estimates
for the negative power. Their common height scale cancels.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open MeasureTheory
open scoped ENNReal

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem tube_wall_rank_cost {p : ℝ} (hp : 0 < p) {A B : Set E3} {H : E3 → ℝ}
    {a c b ρ D : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (hρ : 0 < ρ) (hd : 0 < D)
    (hA : μ A ≤ E a) (hB : E (c * ρ ^ 2) ≤ μ B) (hBm : MeasurableSet B)
    (hlo : ∀ x ∈ A, b ≤ H x) (hhi : ∀ x ∈ B, 0 < H x ∧ H x ≤ D * b) :
    (∫⁻ x in A, E (H x ^ (-p)) ∂μ) ≤
      E (a * D ^ p / (c * ρ ^ 2)) * ∫⁻ x in B, E (H x ^ (-p)) ∂μ := by
  have hn := neg_nonpos.mpr hp.le
  have hl : (∫⁻ x in A, E (H x ^ (-p)) ∂μ) ≤ E (b ^ (-p)) * E a := by
    refine le_trans ?_ (mul_le_mul_right hA _)
    rw [← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx =>
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hb (hlo x hx) hn)
  have hu : E ((D * b) ^ (-p)) * E (c * ρ ^ 2) ≤
      ∫⁻ x in B, E (H x ^ (-p)) ∂μ := by
    refine (mul_le_mul_right hB _).trans ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hBm fun x hx => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (hhi x hx).1 (hhi x hx).2 hn)
  refine hl.trans (le_trans ?_ (mul_le_mul_right hu _))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ (-p)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (D * b) ^ (-p)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ a * D ^ p / (c * ρ ^ 2))]
  apply le_of_eq
  congr 1
  rw [Real.mul_rpow hd.le hb.le, Real.rpow_neg hd.le]
  field_simp

end RemovableSingularityLean.OneSidedCurvature
