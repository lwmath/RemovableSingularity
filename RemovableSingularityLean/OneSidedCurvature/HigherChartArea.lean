/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherChartDensity
public import RemovableSingularityLean.LocalGeometry.SVArea
import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import RemovableSingularityLean.LocalGeometry.LogGapImage
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Transport of supported tests through an oriented chart

§4. The inverse determinant of the projected frame is
the density for the normalized surface measure on the plane. For
Lebesgue measure the additional factor is the same on every chart.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : Plane)

variable {X : Plane → E3} {Q : E3 →L[ℝ] Plane} {x : E3} {r : ℝ} {J : Plane → ℝ}

attribute [local instance] sv_plane_haar

/-- On the full chart disk, transfer both the integrability criterion
and the value of the integral for an arbitrary ambient function. -/
theorem higher_area_disk (hc : ∀ y ∈ B r, ContDiffAt ℝ 2 X y)
    (hq : ∀ y ∈ B r, Q (X y - x) = y)
    (ha : ∀ y ∈ B r, J y * joArea X y = 1) (d : E3 → ℝ) :
    (IntegrableOn d (X '' B r) (surfaceMeasure E3) ↔
      IntegrableOn (fun y => d (X y) / J y) (B r)) ∧
    (∫ z in X '' B r, d z ∂surfaceMeasure E3) =
      (∫ y in B r, d (X y) / J y ∂surfaceMeasure Plane) ∧
    (∫ z in X '' B r, d z ∂surfaceMeasure E3) =
      svAreaFactor * ∫ y in B r, d (X y) / J y := by
  have hinj : InjOn X (B r) := by
    intro y hy z hz h
    exact (hq y hy).symm.trans ((congrArg (fun w => Q (w - x)) h).trans (hq z hz))
  have hi (y) (hy : y ∈ B r) : Function.Injective (fderiv ℝ X y) :=
    Function.LeftInverse.injective (higher_projection_deriv hc hq y hy)
  have hX : ContDiffOn ℝ 2 X (B r) := fun y hy => (hc y hy).contDiffWithinAt
  have h₁ (y) (hy : y ∈ B r) : ContDiffAt ℝ 1 X y := (hc y hy).of_le (by decide)
  have he : EqOn (fun y => gapJac X y * (d ∘ X) y) (fun y => d (X y) / J y) (B r) := by
    intro y hy
    have hj : gapJac X y = (J y)⁻¹ := (inv_eq_of_mul_eq_one_right (ha y hy)).symm
    change gapJac X y * d (X y) = d (X y) / J y
    rw [hj, div_eq_mul_inv, mul_comm]
  have hμ := Measure.isAddLeftInvariant_eq_smul (surfaceMeasure Plane) volume
  have hv : (∫ z in X '' B r, d z ∂surfaceMeasure E3) =
      ∫ y in B r, d (X y) / J y ∂surfaceMeasure Plane := by
    rw [integral_gap_image isOpen_ball hinj hX hi d, integral_gapParamArea measurableSet_ball h₁]
    exact setIntegral_congr_fun measurableSet_ball he
  refine ⟨?_, hv, ?_⟩
  · rw [integrableOn_gap_image_iff isOpen_ball hinj hX hi,
      integrableOn_gapParamArea_iff measurableSet_ball h₁, integrableOn_congr_fun he measurableSet_ball,
      IntegrableOn, hμ, Measure.restrict_smul]
    exact integrable_smul_measure
      (ENNReal.coe_ne_zero.mpr
        (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (surfaceMeasure Plane) volume).ne')
      ENNReal.coe_ne_top
  rw [hv, hμ, Measure.restrict_smul, integral_smul_nnreal_measure]
  rfl

/-- A test supported in the chart relative to the given surface can be
integrated over the whole surface. Outside the surface it is unrestricted. -/
theorem higher_area_supported {S : Set E3} (hs : embedded_surface S)
    (hm : ∀ y ∈ B r, X y ∈ S) (hc : ∀ y ∈ B r, ContDiffAt ℝ 2 X y)
    (hq : ∀ y ∈ B r, Q (X y - x) = y)
    (ha : ∀ y ∈ B r, J y * joArea X y = 1) (d : E3 → ℝ)
    (hz : ∀ z ∈ S, z ∉ X '' B r → d z = 0) :
    (IntegrableOn d S (surfaceMeasure E3) ↔
      IntegrableOn (fun y => d (X y) / J y) (B r)) ∧
    (∫ z in S, d z ∂surfaceMeasure E3) =
      (∫ y in B r, d (X y) / J y ∂surfaceMeasure Plane) ∧
    (∫ z in S, d z ∂surfaceMeasure E3) =
      svAreaFactor * ∫ y in B r, d (X y) / J y := by
  have hsub : X '' B r ⊆ S := image_subset_iff.mpr hm
  have hzero (z) (hz' : z ∈ S \ X '' B r) : d z = 0 := hz z hz'.1 hz'.2
  have hS := measurableSet_gap_surface hs
  obtain ⟨hi, hμ, hv⟩ := higher_area_disk hc hq ha d
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hsub hzero]
  exact ⟨⟨fun h => hi.mp (h.mono_set hsub), fun h =>
    (hi.mpr h).of_forall_sdiff_eq_zero hS hzero⟩, hμ, hv⟩

end RemovableSingularityLean.OneSidedCurvature
