/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialRadius
public import RemovableSingularityLean.Weights.InitialMeasure
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Integrability of the initial inverse moment

§6. Continuity of the variable radius on the surface
ensures measurability for the radial measure. Thus the finite
nonnegative integral bound gives the ordinary integral estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature

theorem initial_real {S A : Set E3} {α ε M p C : ℝ} (hs : embedded_surface S)
    (hp : proper_in S P₀) (hA : MeasurableSet A) (hpos : 0 < initialMass S α ε M)
    (hC : 0 ≤ C)
    (h : (∫⁻ x in S ∩ A, E (initialWeight S α ε M x) *
      E (relativeCurvatureRadius S x ^ p) ∂radialMeasure) ≤ E C) :
    let g := fun x => initialWeight S α ε M x * relativeCurvatureRadius S x ^ p
    IntegrableOn g (S ∩ A) radialMeasure ∧
    (∫ x in S ∩ A, g x ∂radialMeasure) ≤ C := by
  intro g
  have hw : Measurable (initialWeight S α ε M) := by
    have ht : Measurable logRadius := measurable_norm.log.neg
    unfold initialWeight initialProfile
    fun_prop
  have hm : MeasurableSet (S ∩ A) := (measurableSet_gap_surface hs).inter hA
  have hr : AEMeasurable (relativeCurvatureRadius S) (radialMeasure.restrict (S ∩ A)) :=
    ((initial_radius_continuous hs hp).mono inter_subset_left).aemeasurable hm
  have hg : AEStronglyMeasurable g (radialMeasure.restrict (S ∩ A)) :=
    (hw.aemeasurable.mul (hr.pow_const p)).aestronglyMeasurable
  have hn (x : E3) : 0 ≤ initialWeight S α ε M x :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (rpow_nonneg (norm_nonneg _) _)) (exp_pos _).le
  have hnn : ∀ᵐ x ∂radialMeasure.restrict (S ∩ A), 0 ≤ g x :=
    .of_forall fun x => mul_nonneg (hn x) (Real.rpow_nonneg
      (div_nonneg ENNReal.toReal_nonneg (norm_nonneg x)) _)
  have he : (∫⁻ x in S ∩ A, E (g x) ∂radialMeasure) ≤ E C := by
    simpa only [g, ENNReal.ofReal_mul (hn _)] using h
  have hi := (lintegral_ofReal_ne_top_iff_integrable hg hnn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at he
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp he⟩

end RemovableSingularityLean.Weights
