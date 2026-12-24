/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeSelection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# The boundary measure in surface coordinates

§6. The same inverse square moment controls the faces
and the complement of the retained cubes. No bound on this moment
is imposed at the current stage.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_cube_mass_area {S A : Set E3} {W P : E3 → ℝ}
    (hA : MeasurableSet A) (ha : A ⊆ S)
    (hd : ∀ x ∈ A, 0 ≤ relativeCurvatureRadius S x)
    (hw : ∀ x ∈ A, 0 ≤ W x * P x)
    (hf : IsFiniteMeasure (bandCubeMass S A W P)) :
    let w := A.indicator (fun x => ‖x‖ ^ (-2 : ℝ) * P x * W x)
    let r := fun x => 1 / (relativeCurvatureRadius S x)^2
    let f := fun x => w x * r x
    AEStronglyMeasurable f ((μ).restrict S) →
      IntegrableOn f S μ ∧ ∀ U : Set E3, MeasurableSet U →
        (∫ x in S ∩ U, f x ∂μ) = (bandCubeMass S A W P).real U := by
  intro w r f hm
  let d := fun x : E3 => ENNReal.ofReal (‖x‖ ^ (-2 : ℝ))
  have hd' : Measurable d := (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  have hn (x) : 0 ≤ f x := by
    unfold f w r
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,mul_assoc _ (P x) (W x),mul_comm (P x)]
      exact mul_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (hw x hx)) (by positivity)
    rw [indicator_of_notMem hx,zero_mul]
  have eq (U : Set E3) (hu : MeasurableSet U) :
      bandCubeMass S A W P U = ∫⁻ x in S ∩ U, ENNReal.ofReal (f x) ∂μ := by
    rw [bandCubeMass,withDensity_apply _ hu,Measure.restrict_restrict hu,radialMeasure,
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hd' _ (hu.inter hA)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hi : (∫⁻ x in S ∩ U, ENNReal.ofReal (f x) ∂μ) =
        ∫⁻ x in U ∩ A, ENNReal.ofReal (f x) ∂μ := by
      have hh : (fun x => ENNReal.ofReal (f x)) =
          A.indicator (fun x => ENNReal.ofReal (f x)) := by
        funext x
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
        rw [indicator_of_notMem hx]
        simp only [f,w,indicator_of_notMem hx,zero_mul,ENNReal.ofReal_zero]
      conv_lhs => rw [hh]
      rw [lintegral_indicator hA,Measure.restrict_restrict hA,show A ∩ (S ∩ U) = U ∩ A by ext x; exact
        ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,ha h.2,h.1⟩⟩]
    rw [hi]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hu.inter hA)] with x hx
    simp only [Pi.mul_apply,d,f,w,r,indicator_of_mem hx.2,rpow_neg (hd x hx.2),rpow_two,
      ← ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg x) (-2))]
    congr 1
    ring
  have hint : IntegrableOn f S μ := by
    refine ⟨hm,(hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mpr ?_⟩
    have H := eq univ MeasurableSet.univ
    rw [inter_univ] at H
    rw [← H]
    exact measure_lt_top _ _
  refine ⟨hint,fun U hu => ?_⟩
  rw [Measure.real,eq U hu,← ofReal_integral_eq_lintegral_ofReal
    (hint.mono_set inter_subset_left) (Filter.Eventually.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

end RemovableSingularityLean.Weights
