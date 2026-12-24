/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import RemovableSingularityLean.LocalGeometry.SVArea
import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import RemovableSingularityLean.LocalGeometry.LogGapImage
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Transfer of a vanishing chart integral to the surface

§2. The coordinate measure gives integrability on the
patch, and the zero extension contributes nothing off that patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {M : Set E3} {N : E3 → E3}

/-- An integrable chart density of zero integral has the same properties
on the entire surface if the density vanishes away from the patch. -/
theorem sv_area_zero (p : SVPatch M N) {d : E3 → ℝ} (hM : MeasurableSet M)
    (hs : ∀ y ∈ M, y ∉ p.O → d y = 0)
    (hi : IntegrableOn (fun x => joArea p.X x * d (p.X x)) (ball 0 p.r))
    (hz : (∫ x in ball 0 p.r, joArea p.X x * d (p.X x)) = 0) :
    IntegrableOn d M (surfaceMeasure E3) ∧ (∫ y in M, d y ∂surfaceMeasure E3) = 0 := by
  let _ := sv_plane_haar
  have hX : ContDiffOn ℝ 2 p.X (ball 0 p.r) :=
    fun x hx => (p.hc x (ball_subset_closedBall hx)).contDiffWithinAt
  have hd : IntegrableOn d (p.X '' ball 0 p.r) (surfaceMeasure E3) := by
    refine (integrableOn_gap_image_iff isOpen_ball ((sv_patch_inj p).mono ball_subset_closedBall)
      hX (fun x hx => p.hi x (ball_subset_closedBall hx)) d).mpr ?_
    refine (integrableOn_gapParamArea_iff measurableSet_ball
      (fun x hx => (p.hc x (ball_subset_closedBall hx)).of_le (by decide)) _).mpr ?_
    rw [IntegrableOn, Measure.isAddLeftInvariant_eq_smul (surfaceMeasure Plane) volume,
      Measure.restrict_smul]
    exact hi.smul_measure_nnreal
  have he : d =ᵐ[(surfaceMeasure E3).restrict M] p.O.indicator d := by
    filter_upwards [ae_restrict_mem hM] with y hy
    by_cases h : y ∈ p.O
    · exact (indicator_of_mem h d).symm
    · exact (hs y hy h).trans (indicator_of_notMem h d).symm
  constructor
  · rw [IntegrableOn, integrable_congr he, integrable_indicator_iff p.ho.measurableSet,
      IntegrableOn, Measure.restrict_restrict' hM, inter_comm, p.hiso]
    exact hd
  · rw [integral_congr_ae he, integral_indicator p.ho.measurableSet,
      Measure.restrict_restrict' hM, inter_comm, p.hiso,
      (sv_area p.hc p.hi (sv_patch_inj p) hd).2, hz, mul_zero]

end RemovableSingularityLean.LocalGeometry
