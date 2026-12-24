/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherChartArea
import RemovableSingularityLean.LocalGeometry.LogGapImage
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Almost everywhere statements and square integrability in a projected chart

§4. The projection inverts the chart differential, so the
area density is positive on the disk. On a smaller closed disk both
the density and its reciprocal are bounded. These bounds need only
hold on the chosen chart.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)

variable {X : Plane → E3} {Q : E3 →L[ℝ] Plane} {x : E3} {r R : ℝ}

attribute [local instance] sv_plane_haar

/-- The area density preserves null sets in both directions. The predicate
does not need to be measurable. -/
theorem higher_ae_image_iff (hc : ∀ y ∈ B r, ContDiffAt ℝ 2 X y)
    (hq : ∀ y ∈ B r, Q (X y - x) = y) (p : E3 → Prop) :
    (∀ᵐ z ∂(surfaceMeasure E3).restrict (X '' B r), p z) ↔
      ∀ᵐ y ∂volume.restrict (B r), p (X y) := by
  have hinj : InjOn X (B r) := by
    intro y hy z hz h
    exact (hq y hy).symm.trans ((congrArg (fun w => Q (w - x)) h).trans (hq z hz))
  have hi (y) (hy : y ∈ B r) : Function.Injective (fderiv ℝ X y) :=
    Function.LeftInverse.injective (higher_projection_deriv hc hq y hy)
  have hX : ContDiffOn ℝ 2 X (B r) := fun y hy => (hc y hy).contDiffWithinAt
  have hJ : ContinuousOn (gapJac X) (B r) := fun y hy =>
    (jo_area_smooth (hc y hy) (hi y hy)).continuousAt.continuousWithinAt
  have hm : AEMeasurable (fun y => ENNReal.ofReal (gapJac X y))
      ((surfaceMeasure Plane).restrict (B r)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hJ).aemeasurable measurableSet_ball
  rw [ae_gap_image_iff isOpen_ball hinj hX hi, gapParamArea,
    restrict_withDensity measurableSet_ball, ae_withDensity_iff' hm,
    Measure.isAddLeftInvariant_eq_smul (surfaceMeasure Plane) volume, Measure.restrict_smul,
    Measure.ae_smul_measure_iff
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (surfaceMeasure Plane) volume).ne']
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_ball] with y hp hy
    exact hp (ENNReal.ofReal_ne_zero_iff.mpr (gapJac_pos (hi y hy)))
  · exact fun h => h.mono fun _ hy _ => hy

/-- A measurable representative in the chart extends along the fixed
projection. The representative outside the image is irrelevant. -/
theorem higher_aestronglyMeasurable_image_iff {V : Type*} [TopologicalSpace V]
    (hc : ∀ y ∈ B r, ContDiffAt ℝ 2 X y) (hq : ∀ y ∈ B r, Q (X y - x) = y) (G : E3 → V) :
    AEStronglyMeasurable G ((surfaceMeasure E3).restrict (X '' B r)) ↔
      AEStronglyMeasurable (G ∘ X) (volume.restrict (B r)) := by
  constructor
  · intro h
    have hc' : ContinuousOn X (B r) := fun y hy => (hc y hy).continuousAt.continuousWithinAt
    have hm := hc'.aemeasurable (μ := volume) measurableSet_ball
    refine ⟨_, h.stronglyMeasurable_mk.comp_measurable hm.measurable_mk, ?_⟩
    have he : G ∘ X =ᵐ[volume.restrict (B r)] h.mk G ∘ X :=
      (higher_ae_image_iff hc hq (fun z => G z = h.mk G z)).mp h.ae_eq_mk
    exact he.trans (hm.ae_eq_mk.fun_comp (h.mk G))
  · intro h
    have hm : Measurable (fun z => Q (z - x)) :=
      (Q.continuous.comp (continuous_id.sub continuous_const)).measurable
    refine ⟨_, h.stronglyMeasurable_mk.comp_measurable hm, ?_⟩
    apply (higher_ae_image_iff hc hq _).mpr
    filter_upwards [h.ae_eq_mk, ae_restrict_mem measurableSet_ball] with y he hy
    simpa only [Function.comp_apply, hq y hy] using he

/-- On an interior disk the area weight can be removed when checking
integrability. -/
theorem higher_integrable_image_iff (hrR : r < R) (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 X y)
    (hq : ∀ y ∈ B R, Q (X y - x) = y) (d : E3 → ℝ) :
    IntegrableOn d (X '' B r) (surfaceMeasure E3) ↔ IntegrableOn (d ∘ X) (B r) := by
  have hsub : K r ⊆ B R := closedBall_subset_ball hrR
  have hi (y) (hy : y ∈ K r) : Function.Injective (fderiv ℝ X y) :=
    Function.LeftInverse.injective (higher_projection_deriv hc hq y (hsub hy))
  have hJ : ContinuousOn (joArea X) (K r) := fun y hy =>
    (jo_area_smooth (hc y (hsub hy)) (hi y hy)).continuousAt.continuousWithinAt
  have hn (y) (hy : y ∈ K r) : joArea X y ≠ 0 := (gapJac_pos (hi y hy)).ne'
  have hu : B r ⊆ B R := ball_subset_ball hrR.le
  have ha := higher_area_disk (J := (joArea X)⁻¹) (Q := Q) (x := x)
    (fun y hy => hc y (hu hy)) (fun y hy => hq y (hu hy))
    (fun y hy => inv_mul_cancel₀ (hn y (ball_subset_closedBall hy))) d
  rw [ha.1]
  constructor
  · intro h
    refine (h.integrable.mul_of_top_right (jo_disk_memLp (hJ.inv₀ hn) ∞)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact mul_div_cancel₀ _ (inv_ne_zero (hn y (ball_subset_closedBall hy)))
  · intro h
    refine (h.integrable.mul_of_top_right (jo_disk_memLp hJ ∞)).congr ?_
    filter_upwards with y
    simp only [Pi.mul_apply, Function.comp_apply, Pi.inv_apply, div_inv_eq_mul, mul_comm]

/-- Square integrability of an ambient vector field is equivalent to
square integrability of its pullback with respect to planar volume. -/
theorem higher_memLp_two_image_iff {V : Type*} [NormedAddCommGroup V]
    (hrR : r < R) (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 X y)
    (hq : ∀ y ∈ B R, Q (X y - x) = y) (G : E3 → V) :
    MemLp G 2 ((surfaceMeasure E3).restrict (X '' B r)) ↔
      MemLp (G ∘ X) 2 (volume.restrict (B r)) := by
  have hu : B r ⊆ B R := ball_subset_ball hrR.le
  have hm := higher_aestronglyMeasurable_image_iff (fun y hy => hc y (hu hy))
    (fun y hy => hq y (hu hy)) G
  have hi := higher_integrable_image_iff hrR hc hq (fun z => ‖G z‖ ^ 2)
  constructor
  · intro h
    have hg := h.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm (hm.mp hg)).mpr
      (hi.mp ((memLp_two_iff_integrable_sq_norm hg).mp h))
  · intro h
    have hg := h.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm (hm.mpr hg)).mpr
      (hi.mpr ((memLp_two_iff_integrable_sq_norm hg).mp h))

end RemovableSingularityLean.OneSidedCurvature
