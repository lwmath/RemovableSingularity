/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeChoice
public import RemovableSingularityLean.OneSidedCurvature.WeightReference
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Measurability of the curvature defect

§4. On a regular chart, replacing the normal
and shape by their simultaneous negatives preserves the value, including
at a perpendicular tie. No measurable choice of defining equation is needed.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal

variable {S U : Set E3} {N : E3 → E3} {A₀ : E3 → E3 →L[ℝ] E3}

theorem tube_defect_local {x : E3} {g : E3 → ℝ} (hs : embedded_surface S)
    (hx : x ∈ S) (hg : defines_surface_at 2 g S x) :
    let n := gapLocalNormal g
    let A := (fderiv ℝ n x).comp
      (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (n x)).smulRight (n x))
    tubeDefect S N A₀ x =
      tubeChoice ⟪n x,N x⟫ (tubeDistance A (A₀ x) 1) (tubeDistance A (A₀ x) (-1)) := by
  intro n A
  unfold tubeDefect
  dsimp only
  rcases tube_local_shape hs hx hg with ⟨hn,ha⟩|⟨hn,ha⟩
  · rw [hn,ha]
  rw [hn,ha,inner_neg_left,tube_choice_neg]

theorem tube_defect_lsc (hs : embedded_surface S) (hn : ContinuousOn N S)
    (ha : ContinuousOn A₀ S) : LowerSemicontinuousOn (tubeDefect S N A₀) S := by
  intro x hx
  obtain ⟨g,hg⟩ := hs x hx
  let n := gapLocalNormal g
  let A := fun y => (fderiv ℝ n y).comp
    (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (n y)).smulRight (n y))
  have hc : ContDiffAt ℝ 1 n x := (gap_local_normal_eventually hg).self_of_nhds.1
  let T : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  have hp : ContDiffAt ℝ 1 (fun y =>
      ContinuousLinearMap.id ℝ E3 - (T (n y)).smulRight (n y)) x :=
    contDiffAt_const.sub ((T.contDiff.contDiffAt.comp x hc).smulRight hc)
  have hA : ContinuousWithinAt A S x :=
    ((hc.continuousAt_fderiv one_ne_zero).clm_comp hp.continuousAt).continuousWithinAt
  have h := tube_choice_lsc (hc.continuousAt.continuousWithinAt.inner (𝕜 := ℝ) (hn x hx))
    (tube_distance_continuous hA (ha x hx) 1)
    (tube_distance_continuous hA (ha x hx) (-1))
  intro r hr
  rw [tube_defect_local hs hx hg] at hr
  filter_upwards [h r hr,self_mem_nhdsWithin,
    (gap_local_normal_eventually hg).filter_mono nhdsWithin_le_nhds] with y hy hyS hy'
  rw [tube_defect_local hs hyS hy'.2.2.1]
  exact hy

theorem tube_defect_measurable {e : E3} {w : E3 → ℝ}
    (hs : embedded_surface S) (hu : S ⊆ U) (he : ‖e‖ = 1)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ U, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1) :
    let D := tubeDefect S (leafNormal (graphHeight e w)) (tubeReference e w)
    Measurable (S.domRestrict D) ∧ AEMeasurable D ((surfaceMeasure E3).restrict S) := by
  intro D
  have hn : ContinuousOn (leafNormal (graphHeight e w)) S := by
    intro x hx
    have hc := (graphHeight_jet_bounds he (hw x (hu hx)) (hl x (hu hx)) le_rfl).1
    have hg : ContinuousAt (gradient (graphHeight e w)) x :=
      (InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp
        (hc.continuousAt_fderiv (by decide))
    have hne : ‖gradient (graphHeight e w) x‖ ≠ 0 := by
      obtain ⟨_,_,h,_,_⟩ := graph_height_reference_normal he (hc.differentiableAt (by decide))
      rw [h]
      positivity
    exact ((hg.norm.inv₀ hne).smul hg).continuousWithinAt
  have hm : Measurable (S.domRestrict D) := (lowerSemicontinuous_restrict_iff.mpr
    (tube_defect_lsc hs hn ((weight_reference he hw hl).mono hu))).measurable
  exact ⟨hm,aemeasurable_restrict_of_measurable_subtype (measurableSet_gap_surface hs) hm⟩

end RemovableSingularityLean.OneSidedCurvature
