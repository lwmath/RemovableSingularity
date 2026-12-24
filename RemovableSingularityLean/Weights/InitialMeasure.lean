/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialWeight
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# The initial weight with respect to radial area

§6. On sets away from zero the radial density
combines with the power in the weight to give the initial kernel.
-/

public section

namespace RemovableSingularityLean.Weights

open MeasureTheory
open scoped ENNReal

/-- Surface area weighted by the inverse square of the radius. -/
@[expose] noncomputable def radialMeasure : Measure E3 :=
  (surfaceMeasure E3).withDensity (fun x => ENNReal.ofReal (‖x‖ ^ (-2 : ℝ)))

theorem initial_measure {A S : Set E3} {α ε M : ℝ} (hm : MeasurableSet A)
    (hn : ∀ x ∈ A, 0 < ‖x‖) (hi : IntegrableOn (initialKernel α ε M) A (surfaceMeasure E3)) :
    IntegrableOn (initialWeight S α ε M) A radialMeasure ∧
    (∫ x in A, initialWeight S α ε M x ∂radialMeasure) =
      (initialMass S α ε M)⁻¹ * (∫ x in A, initialKernel α ε M x ∂surfaceMeasure E3) := by
  let d := fun x : E3 => ENNReal.ofReal (‖x‖ ^ (-2 : ℝ))
  have hd : Measurable d := (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  have hf : ∀ᵐ x ∂(surfaceMeasure E3).restrict A, d x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (d x).toReal • initialWeight S α ε M x) =ᵐ[(surfaceMeasure E3).restrict A]
      (fun x => (initialMass S α ε M)⁻¹ * initialKernel α ε M x) := by
    filter_upwards [ae_restrict_mem hm] with x hx
    dsimp only [d, initialWeight, initialKernel]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg x) _), smul_eq_mul,
      sub_eq_add_neg, Real.rpow_add (hn x hx)]
    ring
  rw [IntegrableOn, radialMeasure, restrict_withDensity hm,
    integrable_withDensity_iff_integrable_smul' hd hf, integral_withDensity_eq_integral_toReal_smul hd hf]
  refine ⟨(Integrable.const_mul hi _).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]

end RemovableSingularityLean.Weights
