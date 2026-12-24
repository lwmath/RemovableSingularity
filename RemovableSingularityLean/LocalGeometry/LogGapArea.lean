/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapAreaCover
public import RemovableSingularityLean.LocalGeometry.LogGapMetric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Positivity

/-!
# Area formula for an injective regular surface chart

§2. At each point compare with the tangent map,
using the continuity and positivity of its two-dimensional Jacobian. The
result applies to compact sets without a boundary regularity assumption.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {f : Plane → Space} {k : Set Plane}

/-- Area on every Borel part of a compact C¹ patch in three-space. -/
theorem gap_area_image (hk : IsCompact k) (hinj : InjOn f k)
    (hf : ∀ x ∈ k, ContDiffAt ℝ 1 f x)
    (hi : ∀ x ∈ k, Function.Injective (fderiv ℝ f x))
    {s : Set Plane} (hs : MeasurableSet s) (hsk : s ⊆ k) :
    surfaceMeasure Space (f '' s) = gapParamArea f s := by
  refine gap_area_of_local_comparison hk hinj
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ hs hsk
  intro K hK x hx
  obtain ⟨O, ho, hxo, hd⟩ := gap_metric_comparison (hf x hx) (hi x hx) hK
  have hj : ContinuousAt (gapJac f) x := continuousAt_gap_normDet (hf x hx)
  have hlt : gapJac f x < K * gapJac f x := lt_mul_of_one_lt_left (gapJac_pos (hi x hx)) hK
  have hn : ∀ᶠ y in 𝓝 x, gapJac f x < K * gapJac f y ∧ gapJac f y < K * gapJac f x :=
    (continuousAt_const.eventually_lt (hj.const_mul K) hlt).and
      (hj.eventually_lt continuousAt_const hlt)
  obtain ⟨V, hV, hv, hxv⟩ := _root_.mem_nhds_iff.mp hn
  refine ⟨O ∩ V, ho.inter hv, ⟨hxo, hxv⟩, ?_⟩
  intro t ht htk htU
  refine gap_area_compare ht (hinj.mono htk) (hi x hx) (zero_le_one.trans hK.le)
    (fun y hy z hz => hd y (htU hy).1 z (htU hz).1) ?_
  intro y hy
  exact ⟨(hV (htU hy).2).1.le, (hV (htU hy).2).2.le⟩

/-- Pushforward version for the normalized measure used in `has_energy`. -/
theorem gap_map_paramArea (hk : IsCompact k) (hinj : InjOn f k)
    (hf : ∀ x ∈ k, ContDiffAt ℝ 1 f x)
    (hi : ∀ x ∈ k, Function.Injective (fderiv ℝ f x)) :
    Measure.map f ((gapParamArea f).restrict k) = (surfaceMeasure Space).restrict (f '' k) := by
  classical
  have hc : ContinuousOn f k := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hm := hk.measurableSet
  ext s hs
  have ht : MeasurableSet (f ⁻¹' s ∩ k) := by
    have hu := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const hm
    have he : f ⁻¹' s ∩ k = (k.piecewise f (fun _ => 0)) ⁻¹' s ∩ k := by
      ext x
      by_cases hx : x ∈ k <;> simp [hx]
    rw [he]
    exact (hu hs).inter hm
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hm) hs,
    Measure.restrict_apply' hm, Measure.restrict_apply hs,
    ← gap_area_image hk hinj hf hi ht inter_subset_right, image_preimage_inter]

/-- Integrating in the induced measure is weighting by the area of
the differential. This identity does not require injectivity. -/
theorem integral_gapParamArea (hk : MeasurableSet k)
    (hf : ∀ x ∈ k, ContDiffAt ℝ 1 f x) (g : Plane → ℝ) :
    (∫ x in k, g x ∂gapParamArea f) =
    ∫ x in k, gapJac f x * g x ∂surfaceMeasure Plane := by
  have hc : ContinuousOn (gapJac f) k := fun x hx =>
    (continuousAt_gap_normDet (hf x hx)).continuousWithinAt
  have hm : AEMeasurable (fun x => (gapJac f x).toNNReal) ((surfaceMeasure Plane).restrict k) :=
    (continuous_real_toNNReal.comp_continuousOn hc).aemeasurable hk
  unfold gapParamArea
  simp only [ENNReal.ofReal]
  rw [setIntegral_withDensity_eq_setIntegral_smul₀ hm g hk]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (gapJac_nonneg _ _), smul_eq_mul]

/-- Scalar area formula. The test only needs to be measurable for the
restricted surface measure. -/
theorem integral_gap_area_image (hk : IsCompact k) (hinj : InjOn f k)
    (hf : ∀ x ∈ k, ContDiffAt ℝ 1 f x)
    (hi : ∀ x ∈ k, Function.Injective (fderiv ℝ f x))
    {d : Space → ℝ} (hd : AEStronglyMeasurable d ((surfaceMeasure Space).restrict (f '' k))) :
    (∫ y in f '' k, d y ∂surfaceMeasure Space) =
    ∫ x in k, gapJac f x * d (f x) ∂surfaceMeasure Plane := by
  have hc : ContinuousOn f k := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  rw [← gap_map_paramArea hk hinj hf hi] at hd ⊢
  rw [integral_map (hc.aemeasurable hk.measurableSet) hd]
  exact integral_gapParamArea hk.measurableSet hf (fun x => d (f x))

end RemovableSingularityLean.LocalGeometry
