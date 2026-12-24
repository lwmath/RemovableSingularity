/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
import RemovableSingularityLean.LocalGeometry.LogGapImage
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum

/-!
# L² convergence of the lifted partial derivatives

§4. The two coefficient vectors of the lift and the area
density are bounded on the closed inner disk. Each bound can depend
on the chart and is fixed throughout the approximation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature.HigherFluxChart

open Set Metric MeasureTheory Filter LocalGeometry
open scoped ENNReal ContDiff Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun r : ℝ => volume.restrict (B r)

variable {F : E3 → E3 → ℝ} {S : Set E3} (A : HigherFluxChart F S)

attribute [local instance] sv_plane_haar

private theorem area_le :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (gapParamArea A.X).restrict (B A.r) ≤ C • μ A.r := by
  have hc (y) (hy : y ∈ B A.R) := (A.graph y hy).1
  have hq (y) (hy : y ∈ B A.R) := (A.graph y hy).2.2.2.2.2.1
  have hsub : K A.r ⊆ B A.R := closedBall_subset_ball A.hrR
  have hJ : ContinuousOn (gapJac A.X) (K A.r) := fun y hy =>
    (jo_area_smooth (hc y (hsub hy)) (Function.LeftInverse.injective
      (higher_projection_deriv hc hq y (hsub hy)))).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hJ
  let c := Measure.addHaarScalarFactor (surfaceMeasure Plane) volume
  refine ⟨ENNReal.ofReal M * c, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top, ?_⟩
  have he : (surfaceMeasure Plane).restrict (B A.r) = (c : ℝ≥0∞) • μ A.r := by
    rw [Measure.isAddLeftInvariant_eq_smul (surfaceMeasure Plane) volume, Measure.restrict_smul]
    rfl
  rw [gapParamArea, restrict_withDensity measurableSet_ball, mul_smul, ← he, ← withDensity_const]
  refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM y (ball_subset_closedBall hy)))

private theorem image_limit {G : ℕ → E3 → E3}
    (hm : ∀ n, MemLp (G n ∘ A.X) 2 (μ A.r))
    (ht : Tendsto (fun n => eLpNorm (G n ∘ A.X) 2 (μ A.r)) atTop (𝓝 0)) :
    (∀ n, MemLp (G n) 2 ((surfaceMeasure E3).restrict (S ∩ A.O))) ∧
    Tendsto (fun n => eLpNorm (G n) 2 ((surfaceMeasure E3).restrict (S ∩ A.O))) atTop (𝓝 0) := by
  have hc (y) (hy : y ∈ B A.R) := (A.graph y hy).1
  have hq (y) (hy : y ∈ B A.R) := (A.graph y hy).2.2.2.2.2.1
  have hsub : B A.r ⊆ B A.R := ball_subset_ball A.hrR.le
  have hi (y) (hy : y ∈ B A.r) : Function.Injective (fderiv ℝ A.X y) :=
    Function.LeftInverse.injective (higher_projection_deriv hc hq y (hsub hy))
  have hinj : InjOn A.X (B A.r) := by
    intro y hy z hz h
    exact (hq y (hsub hy)).symm.trans ((congrArg (fun w => A.Q (w - A.x)) h).trans
      (hq z (hsub hz)))
  have hX : ContDiffOn ℝ 2 A.X (B A.r) :=
    fun y hy => (hc y (hsub hy)).contDiffWithinAt
  have hv (n) := (higher_memLp_two_image_iff A.hrR hc hq (G n)).mpr (hm n)
  rw [A.image]
  refine ⟨hv,?_⟩
  obtain ⟨C,hC,hle⟩ := A.area_le
  have hu := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.rpow_ne_top_of_nonneg
    (ENNReal.toReal_nonneg (a := 1 / (2 : ℝ≥0∞))) hC))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) ?_
  intro n
  change eLpNorm (G n) 2 ((surfaceMeasure E3).restrict (A.X '' B A.r)) ≤ _
  have h := (hv n).aestronglyMeasurable
  rw [← gap_map_paramArea_open isOpen_ball hinj hX hi] at h ⊢
  rw [eLpNorm_map_measure h (hX.continuousOn.aemeasurable measurableSet_ball)]
  exact eLpNorm_le_of_measure_le_smul hle

/-- Convergence of both coordinate partials in L² implies convergence of
the corresponding tangent vector fields in surface L² on this chart. -/
theorem liftLp {Z : ℕ → Plane → Fin 2 → ℝ} {G : ℕ → E3 → E3}
    (hZ : ∀ n i, MemLp (fun y => Z n y i) 2 (μ A.r))
    (ht : ∀ i, Tendsto (fun n => eLpNorm (fun y => Z n y i) 2 (μ A.r)) atTop (𝓝 0))
    (he : ∀ n, ∀ᵐ y ∂(μ A.r), G n (A.X y) = higherLift A.Q A.E y (Z n y)) :
    (∀ n, MemLp (G n) 2 ((surfaceMeasure E3).restrict (S ∩ A.O))) ∧
    Tendsto (fun n => eLpNorm (G n) 2 ((surfaceMeasure E3).restrict (S ∩ A.O))) atTop (𝓝 0) := by
  let v := fun i j y => A.Q (A.E i y) j
  let W := fun j y => v 0 j y • A.E 0 y + v 1 j y • A.E 1 y
  let u := fun n i y => Z n y i
  have hE (i) : ContinuousOn (A.E i) (K A.r) := by
    intro y hy
    obtain ⟨_,_,_,_,_,_,_,h,_⟩ := A.graph y (closedBall_subset_ball A.hrR hy)
    exact (h i).continuousAt.continuousWithinAt
  have hv (i j) : ContinuousOn (v i j) (K A.r) :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
      (A.Q.continuous.comp_continuousOn (hE i))
  have hW (i) : MemLp (W i) ∞ (μ A.r) :=
    jo_disk_memLp (((hv 0 i).smul (hE 0)).add ((hv 1 i).smul (hE 1))) ∞
  have hG (n) : G n ∘ A.X =ᵐ[μ A.r] u n 0 • W 0 + u n 1 • W 1 := by
    filter_upwards [he n] with y hy
    change G n (A.X y) = Z n y 0 • W 0 y + Z n y 1 • W 1 y
    simp only [hy, higherLift, higherAmbient, higherComponents,
      EuclideanSpace.basisFun_repr, Fin.sum_univ_two, add_smul, W, v,
      smul_add, smul_smul, mul_comm (Z n y 0), mul_comm (Z n y 1)]
    rw [add_add_add_comm]
  refine A.image_limit (fun n => MemLp.ae_eq (hG n).symm
    (((hZ n 0).smul (hW 0)).add ((hZ n 1).smul (hW 1)))) ?_
  have hs (i) := ENNReal.Tendsto.mul_const (ht i) (Or.inr (hW i).eLpNorm_ne_top)
  have hl := (hs 0).add (hs 1)
  rw [zero_mul,zero_mul,zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) ?_
  intro n
  exact (eLpNorm_congr_ae (p := 2) (hG n)).le.trans
    ((eLpNorm_add_le (by norm_num)).trans (add_le_add
      (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (hW 0).aestronglyMeasurable)
      (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 (hW 1).aestronglyMeasurable)))

end RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
