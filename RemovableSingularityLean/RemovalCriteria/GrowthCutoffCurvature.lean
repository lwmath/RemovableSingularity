/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthPower
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Curvature contribution of the cutoff

§3. The cutoff is one throughout the open annulus.
Restrict the nonnegative integral to this annulus before discarding
the cutoff factor.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Set LocalGeometry

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem growth_cutoff_curvature {S W : Set E3} {ζ : E3 → ℝ} {s ρ : ℝ} {j : ℕ}
    (hw : closedBall (0 : E3) ρ \ {0} ⊆ W)
    (hζ : ∀ x, growthRadius j ≤ ‖x‖ → ‖x‖ ≤ ρ → ζ x = 1)
    (hi : IntegrableOn (fun x => ‖x‖ ^ s * gapBaseCurvature S x ^ 2 * ζ x ^ 2)
      (S ∩ W) μ) :
    (∫⁻ x in (S ∩ ball (0 : E3) ρ) ∩ {x | growthRadius j < ‖x‖},
      E (‖x‖ ^ s * gapBaseCurvature S x ^ 2) ∂μ) ≤
    E (∫ x in S ∩ W, ‖x‖ ^ s * gapBaseCurvature S x ^ 2 * ζ x ^ 2 ∂μ) := by
  let A := (S ∩ ball (0 : E3) ρ) ∩ {x | growthRadius j < ‖x‖}
  let U := ball (0 : E3) ρ ∩ {x | growthRadius j < ‖x‖}
  have hU : MeasurableSet U := measurableSet_ball.inter
    (measurableSet_lt measurable_const continuous_norm.measurable)
  have hAU : A ⊆ U := fun _ hx => ⟨hx.1.2,hx.2⟩
  have hsub : A ⊆ S ∩ W := by
    intro x hx
    have hr : 0 < growthRadius j := Real.exp_pos _
    exact ⟨hx.1.1,hw ⟨ball_subset_closedBall hx.1.2,
      show x ≠ 0 from norm_pos_iff.mp (hr.trans hx.2)⟩⟩
  have hn : 0 ≤ᵐ[(μ).restrict (S ∩ W)] fun x =>
      ‖x‖ ^ s * gapBaseCurvature S x ^ 2 * ζ x ^ 2 :=
    Eventually.of_forall fun x => mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) s) (sq_nonneg _)) (sq_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hAU (ae_restrict_mem hU)] with x hx
  rw [hζ x hx.2.le (mem_ball_zero_iff.mp hx.1).le,one_pow,mul_one]

end RemovableSingularityLean.RemovalCriteria
