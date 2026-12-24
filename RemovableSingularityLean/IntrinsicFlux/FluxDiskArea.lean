/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.TangentDisk
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.NormNum

/-!
# Comparing area measures on a tangent disk

§5. Orthogonal projection is a left inverse of the graph
and does not increase area. The two-Lipschitz graph map increases area
by a factor of at most four.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory LocalGeometry
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem flux_disk_area {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {R H : ℝ} (h : IsTangentGraphDisk S p i n u R H)
    (hl : LipschitzOnWith 2 (tangentGraph p i n u) (ball 0 R)) :
    let X := tangentGraph p i n u
    let B := ball (0 : Plane) R
    let ν := Measure.map X ((surfaceMeasure Plane).restrict B)
    MeasurableSet (X '' B) ∧ ν ≤ (surfaceMeasure E3).restrict (X '' B) ∧
      (surfaceMeasure E3).restrict (X '' B) ≤ (4 : ℝ≥0∞) • ν := by
  intro X B ν
  obtain ⟨_,_,_,_,_,_,_,P,hP,_,hG,_⟩ := h
  let Q := fun x => P x - P p
  have hi : LeftInvOn Q X B := fun a ha => (hG a ha).2.1
  have hQ : LipschitzWith 1 Q := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    unfold Q
    rw [dist_eq_norm, sub_sub_sub_cancel_right, ← map_sub, dist_eq_norm, NNReal.coe_one]
    exact P.le_of_opNorm_le hP _
  have hm : MeasurableSet B := isOpen_ball.measurableSet
  have hx : MeasurableSet (X '' B) :=
    hm.image_of_continuousOn_injOn hl.continuousOn hi.injOn
  have he (s : Set E3) (hs : MeasurableSet s) :
      ν s = surfaceMeasure Plane (X ⁻¹' s ∩ B) := by
    unfold ν
    rw [Measure.map_apply_of_aemeasurable (hl.continuousOn.aemeasurable hm) hs,
      Measure.restrict_apply' hm]
  refine ⟨hx, Measure.le_iff.mpr fun s hs => ?_, Measure.le_iff.mpr fun s hs => ?_⟩
  · rw [he s hs, Measure.restrict_apply hs]
    have hsub : X ⁻¹' s ∩ B ⊆ Q '' (s ∩ X '' B) := by
      intro y hy
      exact ⟨X y, ⟨hy.1, y, hy.2, rfl⟩, hi hy.2⟩
    refine (measure_mono hsub).trans ?_
    have hb := hQ.hausdorffMeasure_image_le (d := 2) (by norm_num) (s ∩ X '' B)
    norm_num at hb
    simp only [surfaceMeasure, smul_apply, smul_eq_mul]
    exact mul_le_mul_right hb _
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, he s hs, ← image_preimage_inter]
  have hb := (hl.mono (inter_subset_right (s := X ⁻¹' s))).hausdorffMeasure_image_le
    (d := 2) (by norm_num)
  rw [ENNReal.rpow_two, ENNReal.coe_two] at hb
  norm_num at hb
  simp only [surfaceMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm 4]
  exact mul_le_mul_right hb _

end RemovableSingularityLean.IntrinsicFlux
