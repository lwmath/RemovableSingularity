/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Integral bound on the closed cores

§5. The finitely many centers have zero
surface measure. At all other points the inverse radius estimate
reduces the weighted square to the core energy.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

theorem flux_core_integral {S V K P : Set E3} {H d k C : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hsel : FluxTurnSelection S V K H d k P A T)
    {R : E3 → E3} {f : E3 → ℝ}
    (h : ∀ x ∈ S, x ∉ fluxOmega S P d k → x ∉ P → f x ≠ 0 →
      0 < fluxRadius S P d k x ∧ ‖R x‖ ≤ C / fluxRadius S P d k x) :
    let Ω := fluxOmega S P d k
    let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    (∀ᵐ x ∂(surfaceMeasure E3).restrict (S \ Ω), x ∉ P) ∧
      (∫⁻ y in S \ Ω, E (f y ^ 2 * ‖R y‖ ^ 2) ∂surfaceMeasure E3) ≤
        E (C^2) * E (2 * (40/(k*d))^2) * W := by
  intro Ω W
  have hP : surfaceMeasure E3 P = 0 := by
    let _ := Measure.nullSingletonClass_hausdorff E3 (zero_lt_two : (0 : ℝ) < 2)
    rw [surfaceMeasure,smul_apply,hsel.1.countable.measure_zero,smul_zero]
  have hp : ∀ᵐ x ∂(surfaceMeasure E3).restrict (S \ Ω), x ∉ P :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hP)
  have hcore := hsel.2.2.2.2.2.2.2.2.2.2.1 f
  have hm : MeasurableSet (S \ Ω) :=
    (measurableSet_gap_surface hs).diff (measurableSet_fluxOmega hs hsel.1)
  refine ⟨hp,?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (hcore.trans
    (mul_le_mul_right (lintegral_mono_set sdiff_subset) _)) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hm,hp] with x hx hxp
  by_cases hf : f x = 0
  · simp [hf]
  have hR := (h x hx.1 hx.2 hxp hf).2
  rw [← ENNReal.ofReal_mul (sq_nonneg C)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hR 2) (sq_nonneg _)).trans_eq ?_)
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,mul_comm (f x ^ 2)]

end RemovableSingularityLean.IntrinsicFlux
