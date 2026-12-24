/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum

/-!
# Curvature cost of a projected disk

§5. The projection bounds the area of the region where
curvature is at least the prescribed threshold. Markov's inequality
then gives the cost even when the curvature integral is infinite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal

/-- A disk covered by a contraction of the high-curvature region gives a
lower bound on the integral of squared curvature. -/
theorem flux_peak_area {S W : Set E3} {b r : ℝ} {a : Plane} {Q : E3 → Plane}
    (hs : embedded_surface S) (hsub : W ⊆ S) (hb : 0 < b) (hr : 0 < r)
    (hQ : LipschitzWith 1 Q)
    (hproj : ball a r ⊆ Q '' {x ∈ W | b ≤ gapBaseCurvature S x}) :
    E ((b * r) ^ 2 * (surfaceMeasure Plane).real (ball 0 1)) ≤
      ∫⁻ x in W, E (gapBaseCurvature S x ^ 2) ∂surfaceMeasure E3 := by
  let μ := surfaceMeasure E3
  let K := fun x => E (gapBaseCurvature S x ^ 2)
  let H := {x | E (b ^ 2) ≤ K x}
  have hm : AEMeasurable K (μ.restrict W) := by
    have hc := (continuousOn_gapBaseCurvature hs).aemeasurable (μ := μ)
      (measurableSet_gap_surface hs)
    exact (hc.mono_measure (Measure.restrict_mono hsub le_rfl)).pow_const 2 |>.ennreal_ofReal
  have hd : surfaceMeasure Plane (ball a r) =
      E (r ^ 2) * surfaceMeasure Plane (ball 0 1) := by
    let _ : (μH[2] : Measure Plane).IsAddHaarMeasure := by
      simpa using (isAddHaarMeasure_hausdorffMeasure («E» := Plane))
    have he := Measure.addHaar_ball_of_pos (μH[2] : Measure Plane) a hr
    rw [surfaceMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, he,
      mul_left_comm]
    simp
  have hcov : ball a r ⊆ Q '' (H ∩ W) := by
    intro z hz
    obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := hproj hz
    exact ⟨x, ⟨ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hb.le hx' 2), hx⟩, rfl⟩
  have ha : surfaceMeasure Plane (ball a r) ≤ μ.restrict W H := by
    refine le_trans ?_ (Measure.le_restrict_apply W H)
    unfold μ
    rw [surfaceMeasure, surfaceMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_right ((measure_mono hcov).trans ?_) _
    simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
      hQ.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (H ∩ W)
  refine le_trans ?_ (mul_meas_ge_le_lintegral₀ hm (E (b ^ 2)))
  rw [mul_pow, mul_assoc, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _)]
  apply mul_le_mul_right _ _
  rw [hd] at ha
  exact (mul_le_mul_right ENNReal.ofReal_toReal_le _).trans ha

end RemovableSingularityLean.IntrinsicFlux
