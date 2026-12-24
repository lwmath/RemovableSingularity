/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftProduct
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Finiteness

/-!
# Integrating the two weighted shift errors

§5. Both comparisons use the same gradient
integral. Keep its coefficient finite so that the upper bound also
applies to a lower integral without a prior measurability proof.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_shift_pair {μ : Measure E3} {a X Z Y W D₀ : E3 → ℝ≥0∞}
    {K C M N : ℝ≥0∞} (hK : K ≠ ⊤) (hC : C ≠ ⊤)
    (hy : AEMeasurable Y μ) (hw : AEMeasurable W μ)
    (hY : (∫⁻ x, (Y x)^2 ∂μ) ≤ M) (hW : (∫⁻ x, (W x)^2 ∂μ) ≤ M)
    (hd : (∫⁻ x, (D₀ x)^2 ∂μ) ≤ N)
    (he : ∀ x, a x * X x ≤ K * (Y x + C * D₀ x) ∧ a x * Z x ≤ W x + C * D₀ x) :
    (∫⁻ x, (a x)^2 * ((X x)^2 + (Z x)^2) ∂μ) ≤
      2 * (K^2 + 1) * (M + C^2 * N) := by
  let P := fun x => (K^2 * 2) * (Y x)^2 + 2 * (W x)^2
  let c := 2 * (K^2 + 1) * C^2
  have hc : c ≠ ⊤ := by unfold c; finiteness
  have hm : AEMeasurable P μ :=
    (aemeasurable_const.mul (hy.pow_const 2)).add (aemeasurable_const.mul (hw.pow_const 2))
  have hh (x) : (a x)^2 * ((X x)^2 + (Z x)^2) ≤ P x + c * (D₀ x)^2 := by
    rw [mul_add,← mul_pow,← mul_pow]
    refine (add_le_add (ENNReal.pow_le_pow_left (he x).1)
      (ENNReal.pow_le_pow_left (he x).2)).trans ?_
    rw [mul_pow]
    refine (add_le_add (mul_le_mul_right flux_shift_square _) flux_shift_square).trans_eq ?_
    unfold P c
    ring
  refine (lintegral_mono hh).trans ?_
  rw [lintegral_add_left' hm,lintegral_const_mul' _ _ hc]
  unfold P
  have hP : AEMeasurable (fun x => (K^2 * 2) * (Y x)^2) μ :=
    aemeasurable_const.mul (hy.pow_const 2)
  rw [lintegral_add_left' hP,
    lintegral_const_mul'' _ (hy.pow_const 2),lintegral_const_mul'' _ (hw.pow_const 2)]
  refine (add_le_add (add_le_add (mul_le_mul_right hY _) (mul_le_mul_right hW _))
    (mul_le_mul_right hd _)).trans_eq ?_
  unfold c
  ring

end RemovableSingularityLean.IntrinsicFlux
