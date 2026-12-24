/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.NormNum

/-!
# Multiplication by continuous coefficients on the comparison disk

§3. The coefficient of each second derivative acts on L⁴ by
multiplication. Factor the action through L∞ so that the estimate uses
only the uniform norm of the coefficient.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem comparison_coefficient (μ : Measure K) :
    ∃ L : C(K, ℝ) →L[ℝ] Lp ℝ ∞ μ, ∀ a, L a =ᵐ[μ] a := by
  have hb (a : C(K, ℝ)) : ∀ᵐ y ∂μ, ‖a y‖ ≤ ‖a‖ :=
    Eventually.of_forall a.norm_coe_le_norm
  have hm (a : C(K, ℝ)) : MemLp a ∞ μ :=
    memLp_top_of_bound a.continuous.aestronglyMeasurable ‖a‖ (hb a)
  let L : C(K, ℝ) →ₗ[ℝ] Lp ℝ ∞ μ :=
    { toFun := fun a => (hm a).toLp a
      map_add' := fun a b => (hm a).toLp_add (hm b)
      map_smul' := fun c a => MemLp.toLp_const_smul c (hm a) }
  refine ⟨L.mkContinuous 1 ?_, fun a => (hm a).coeFn_toLp⟩
  intro a
  change ‖(hm a).toLp a‖ ≤ 1 * ‖a‖
  rw [Lp.norm_toLp, eLpNorm_exponent_top (hm a).aestronglyMeasurable, one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
    (eLpNormEssSup_le_of_ae_bound (hb a))).trans_eq (ENNReal.toReal_ofReal (norm_nonneg _))

/-- The continuous coefficient acts linearly and continuously on L⁴.
A constant coefficient gives the corresponding scalar operator. -/
theorem comparison_product (μ : Measure K) :
    ∃ M : C(K, ℝ) →L[ℝ] (Lp ℝ 4 μ →L[ℝ] Lp ℝ 4 μ),
      (∀ a f, ∀ᵐ y ∂μ, M a f y = a y * f y) ∧
      (∀ c : ℝ, M (ContinuousMap.const K c) = c • ContinuousLinearMap.id ℝ _) := by
  obtain ⟨L, hL⟩ := comparison_coefficient μ
  let B := ContinuousLinearMap.mul ℝ ℝ
  let M := (B.holderL μ ∞ 4 4).comp L
  have hM (a : C(K, ℝ)) (f : Lp ℝ 4 μ) : ∀ᵐ y ∂μ, M a f y = a y * f y := by
    filter_upwards [B.coeFn_holder (r := 4) (L a) f, hL a] with y hy ha
    exact hy.trans (by rw [ha]; rfl)
  refine ⟨M, hM, fun c => ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [hM (ContinuousMap.const K c) f, Lp.coeFn_smul c f] with y hy hf
  exact hy.trans hf.symm

end RemovableSingularityLean.RemovalCriteria
