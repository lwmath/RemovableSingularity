/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
import RemovableSingularityLean.LocalGeometry.LogGapImage
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# L² limits on moving height graphs

§7. The graph projection is linear after a translation.
The comparison of the two L² norms uses the upper bound of the
surface Jacobian on the smaller closed disk, as in HigherLiftLimit.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Filter LocalGeometry OneSidedCurvature
open scoped ENNReal ContDiff Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun r : ℝ => volume.restrict (B r)

variable {X : Plane → E3} {Q : E3 →L[ℝ] Plane} {x : E3} {r R : ℝ}

attribute [local instance] sv_plane_haar

theorem band_curl_scale_image_limit {E : Type*} [NormedAddCommGroup E]
    (hrR : r < R) (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 X y) (hq : ∀ y ∈ B R, Q (X y - x) = y)
    {G : ℕ → E3 → E} (hm : ∀ n, MemLp (G n ∘ X) 2 (μ r))
    (ht : Tendsto (fun n => eLpNorm (G n ∘ X) 2 (μ r)) atTop (𝓝 0)) :
    let ν := (surfaceMeasure E3).restrict (X '' B r)
    (∀ n, MemLp (G n) 2 ν) ∧ Tendsto (fun n => eLpNorm (G n) 2 ν) atTop (𝓝 0) := by
  intro ν
  obtain ⟨C,hC,hle⟩ : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (gapParamArea X).restrict (B r) ≤ C • μ r := by
    have hsub : K r ⊆ B R := closedBall_subset_ball hrR
    have hJ : ContinuousOn (gapJac X) (K r) := fun y hy =>
      (jo_area_smooth (hc y (hsub hy)) (Function.LeftInverse.injective
        (higher_projection_deriv hc hq y (hsub hy)))).continuousAt.continuousWithinAt
    obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hJ
    let c := Measure.addHaarScalarFactor (surfaceMeasure Plane) volume
    refine ⟨ENNReal.ofReal M * c, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top, ?_⟩
    have he : (surfaceMeasure Plane).restrict (B r) = (c : ℝ≥0∞) • μ r := by
      rw [Measure.isAddLeftInvariant_eq_smul (surfaceMeasure Plane) volume, Measure.restrict_smul]
      rfl
    rw [gapParamArea, restrict_withDensity measurableSet_ball, mul_smul, ← he, ← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM y (ball_subset_closedBall hy)))
  have hsub : B r ⊆ B R := ball_subset_ball hrR.le
  have hi (y) (hy : y ∈ B r) : Function.Injective (fderiv ℝ X y) :=
    Function.LeftInverse.injective (higher_projection_deriv hc hq y (hsub hy))
  have hinj : InjOn X (B r) := by
    intro y hy z hz h
    exact (hq y (hsub hy)).symm.trans ((congrArg (fun w => Q (w - x)) h).trans
      (hq z (hsub hz)))
  have hX : ContDiffOn ℝ 2 X (B r) :=
    fun y hy => (hc y (hsub hy)).contDiffWithinAt
  have hv (n) := (higher_memLp_two_image_iff hrR hc hq (G n)).mpr (hm n)
  refine ⟨hv,?_⟩
  have hu := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.rpow_ne_top_of_nonneg
    (ENNReal.toReal_nonneg (a := 1 / (2 : ℝ≥0∞))) hC))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) ?_
  intro n
  change eLpNorm (G n) 2 ((surfaceMeasure E3).restrict (X '' B r)) ≤ _
  have h := (hv n).aestronglyMeasurable
  rw [← gap_map_paramArea_open isOpen_ball hinj hX hi] at h ⊢
  rw [eLpNorm_map_measure h (hX.continuousOn.aemeasurable measurableSet_ball)]
  exact eLpNorm_le_of_measure_le_smul hle


end RemovableSingularityLean.Weights
