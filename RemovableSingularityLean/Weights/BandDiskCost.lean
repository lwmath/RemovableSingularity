/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDiskArea
public import RemovableSingularityLean.Weights.InitialMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cost of one counted atom in the previous inverse moment

§6. The radial density cancels the scale in the dimensionless
radius. The resulting lower bound uses the physical radius squared.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_disk_cost {S : Set E3} {y : E3} {W : E3 → ℝ} {D b s : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hD : 0 < D) (hb : 0 < b) (hs' : 0 < s) (hw : 0 ≤ W y)
    (hm : MeasurableSet (bandDisk S y s)) (ha : E (b * s ^ 2) ≤ μ (bandDisk S y s))
    (h : ∀ z ∈ bandDisk S y s, cappedRadius S (‖z‖ / 100) z ≤ 2*s ∧ W y ≤ D * W z) :
    E (b / (4*D) * W y) ≤ ∫⁻ z in bandDisk S y s,
      E (W z * relativeCurvatureRadius S z ^ (-2 : ℝ)) ∂radialMeasure := by
  have hd : Measurable (fun z : E3 => E (‖z‖ ^ (-2 : ℝ))) :=
    (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  let a := W y / (D * (2*s)^2)
  have han : 0 ≤ a := by unfold a; positivity
  have he : b / (4*D) * W y = a * (b * s^2) := by
    unfold a
    field_simp
    ring
  rw [he,ENNReal.ofReal_mul han,radialMeasure,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hd _ hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (mul_le_mul_right ha (E a)).trans ?_
  rw [← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (hp.1 hz.1).2
  have hc : 0 < cappedRadius S (‖z‖ / 100) z := cappedRadius_pos hs (by positivity) hz.1
  obtain ⟨hl,hu⟩ := h z hz
  have hwz : 0 ≤ W z := nonneg_of_mul_nonneg_right (hw.trans hu) hD
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [relativeCurvatureRadius,Real.rpow_neg hn.le,
    Real.rpow_neg (div_pos hc hn).le,Real.rpow_two,Real.rpow_two,
    show (‖z‖ ^ 2)⁻¹ * (W z * ((cappedRadius S (‖z‖ / 100) z / ‖z‖) ^ 2)⁻¹) =
      W z / (cappedRadius S (‖z‖ / 100) z)^2 by field_simp]
  exact (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ D * (2*s)^2)).trans (by
    rw [mul_div_mul_left _ _ hD.ne']
    exact div_le_div_of_nonneg_left hwz (by positivity) (pow_le_pow_left₀ hc.le hl _))

end RemovableSingularityLean.Weights
