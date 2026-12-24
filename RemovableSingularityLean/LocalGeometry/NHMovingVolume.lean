/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHShiftMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.NormNum

/-!
# Area distortion under a moving planar shift

§2. Control the preimage measure using the inverse Lipschitz
bound on the domain. The normalization converting planar Hausdorff
measure to Lebesgue measure is the same on both sides.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory
open scoped ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {f : E → E} {r R : ℝ}

private theorem nh_moving_preimage {U : Set E}
    (ha : AntilipschitzWith 2 (fun x : U => f x)) (s : Set E) :
    volume (f ⁻¹' s ∩ U) ≤ 4 * volume s := by
  let W := (fun x : U => f x) ⁻¹' s
  have hw : f ⁻¹' s ∩ U = Subtype.val '' W := by
    ext x
    constructor
    · exact fun h => ⟨⟨x,h.2⟩,h.1,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,x.2⟩
  have h := ha.hausdorffMeasure_preimage_le (by norm_num : (0 : ℝ) ≤ 2) s
  rw [ENNReal.coe_two, ENNReal.rpow_two, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] at h
  have : (μH[2] : Measure E).IsAddHaarMeasure := by
    simpa using (isAddHaarMeasure_hausdorffMeasure («E» := E))
  rw [Measure.isAddLeftInvariant_eq_smul volume (μH[2] : Measure E), smul_apply,
    smul_apply, hw, isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num)),
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm (4 : ℝ≥0∞)]
  exact mul_le_mul_right h _

/-- An inverse Lipschitz constant of two costs a factor of four in area. -/
theorem nh_moving_volume (hi : MapsTo f (ball 0 r) (ball 0 R))
    (hl : LipschitzOnWith 2 f (ball 0 r))
    (ha : AntilipschitzWith 2 (fun x : ball (0 : E) r => f x)) :
    Measure.map f (volume.restrict (ball 0 r)) ≤
      (4 : ℝ≥0∞) • volume.restrict (ball (0 : E) R) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply_of_aemeasurable (hl.continuousOn.aemeasurable measurableSet_ball) hs,
    Measure.restrict_apply' measurableSet_ball, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs]
  refine (measure_mono ?_).trans (nh_moving_preimage ha (s ∩ ball 0 R))
  exact fun _ hx => ⟨⟨hx.1,hi hx.2⟩,hx.2⟩

theorem nh_moving_pullback (hi : MapsTo f (ball 0 r) (ball 0 R))
    (hl : LipschitzOnWith 2 f (ball 0 r))
    (ha : AntilipschitzWith 2 (fun x : ball (0 : E) r => f x))
    {A : E → ℝ} (hA : IntegrableOn A (ball 0 R)) (h₀ : ∀ x, 0 ≤ A x) :
    IntegrableOn (fun x => A (f x)) (ball 0 r) ∧
    (∫ x in ball 0 r, A (f x)) ≤ 4 * ∫ x in ball 0 R, A x := by
  have h := nh_moving_volume hi hl ha
  have hm := hl.continuousOn.aemeasurable (μ := volume) measurableSet_ball
  have hu : Integrable A ((4 : ℝ≥0∞) • volume.restrict (ball 0 R)) :=
    hA.integrable.smul_measure (by norm_num)
  have he := hu.mono_measure h
  refine ⟨(integrable_map_measure he.aestronglyMeasurable hm).mp he,?_⟩
  rw [← integral_map hm he.aestronglyMeasurable]
  refine (integral_mono_measure h (ae_of_all _ h₀) hu).trans ?_
  rw [integral_smul_measure, smul_eq_mul]
  norm_num

end RemovableSingularityLean.LocalGeometry
