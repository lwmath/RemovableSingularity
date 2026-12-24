/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Area bound along the first half of a segment

§5. The segment remains in the coordinate disk. On its
first half the affine map contracts distances by a factor of at most
two, so preimages have at most four times the original area.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The point at fraction `t/2` of the segment from `x` to `z`. -/
@[expose] noncomputable def fluxHalfMap (z : Plane) (t : ℝ) (x : Plane) : Plane :=
  x + t • ((1/2 : ℝ) • (z-x))

theorem flux_half_map {R : ℝ} {z : Plane} {t : ℝ}
    (hz : z ∈ ball 0 R) (ht : t ∈ Ioc (0 : ℝ) 1) :
    Measure.map (fluxHalfMap z t) ((surfaceMeasure Plane).restrict (ball 0 R)) ≤
      (4 : ℝ≥0∞) • ((surfaceMeasure Plane).restrict (ball 0 R)) := by
  let a := t * (1/2)
  have ha : 0 ≤ a := by unfold a; linarith only [ht.1]
  have hb : 1/2 ≤ 1 - a := by unfold a; linarith only [ht.2]
  have hb' : 0 ≤ 1 - a := by linarith only [hb]
  have he (x : Plane) : fluxHalfMap z t x = (1-a) • x + a • z := by
    unfold fluxHalfMap a
    rw [smul_smul, smul_sub, sub_smul, one_smul]
    abel
  have hm : MapsTo (fluxHalfMap z t) (ball 0 R) (ball 0 R) := by
    intro x hx
    rw [he]
    exact convex_ball _ _ hx hz hb' ha (sub_add_cancel _ _)
  have hf : Measurable (fluxHalfMap z t) := by
    rw [funext he]
    exact ((continuous_id.const_smul (1-a)).add continuous_const).measurable
  have hl : AntilipschitzWith 2 (fluxHalfMap z t) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [he, he, dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
      norm_smul_of_nonneg hb', ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num; linarith only [hb])
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hs.preimage hf), smul_apply,
    Measure.restrict_apply hs, smul_eq_mul]
  have hsub : fluxHalfMap z t ⁻¹' s ∩ ball 0 R ⊆ fluxHalfMap z t ⁻¹' (s ∩ ball 0 R) :=
    fun _ h => ⟨h.1, hm h.2⟩
  refine (measure_mono hsub).trans ?_
  have h := hl.hausdorffMeasure_preimage_le (d := (2 : ℕ)) (by norm_num) (s ∩ ball 0 R)
  rw [ENNReal.rpow_natCast] at h
  norm_num at h
  simp only [surfaceMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm (4 : ℝ≥0∞)]
  exact mul_le_mul_right h _

end RemovableSingularityLean.IntrinsicFlux
