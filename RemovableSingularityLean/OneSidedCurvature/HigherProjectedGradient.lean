/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
public import RemovableSingularityLean.OneSidedCurvature.HigherChartTest
import RemovableSingularityLean.LocalGeometry.TangentInverse
import RemovableSingularityLean.LocalGeometry.JOFrame

/-!
# Lifting the derivatives of a mollified power

§4. The ambient approximant is the composition with the
fixed projection, so its gradient along the surface is the lift of
the two planar derivatives. Use the same lift for the error.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature.HigherFluxChart

open Metric MeasureTheory Set LocalGeometry Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {S : Set E3} {y : Plane}

theorem projected_gradient (A : HigherFluxChart F S) (hs : embedded_surface S)
    (hy : y ∈ ball 0 A.r) {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) :
    gapBaseGradient S (fun z => u (A.Q (z - A.x))) (A.X y) =
      higherLift A.Q A.E y (fun i => D u y (e i)) := by
  let ψ := fun z => u (A.Q (z - A.x))
  have hy' := ball_subset_ball A.hrR.le hy
  have hc := (A.graph y hy').1.differentiableAt (by decide)
  have he := (A.graph y hy').2.2.2.2.2.2.2.2
  have hm : ∀ᶠ z in 𝓝 y, A.X z ∈ S :=
    (isOpen_ball.eventually_mem hy').mono fun z hz => (A.graph z hz).2.2.2.2.1.1
  obtain ⟨f,hf,hn⟩ := exists_tangent_equation hs hm.self_of_nhds
  have hn' := norm_gapBaseNormal hs hm.self_of_nhds
  have ht (i) : ⟪gapBaseNormal S (A.X y) (A.X y), A.E i y⟫ = 0 := by
    have h := tangent_normal_deriv_zero hf hc hm (A.Q (A.E i y))
    rwa [he.2.2.2.2 i, ← hn] at h
  have hg : ⟪gapBaseNormal S (A.X y) (A.X y),gapBaseGradient S ψ (A.X y)⟫ = 0 := by
    rw [gapBaseGradient, NormedSpace.normalize_eq_self_of_norm_eq_one hn',
      gapTangentialGradient, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn', one_pow, mul_one, sub_self]
  have hψ : ContDiff ℝ 1 ψ :=
    hu.comp (A.Q.contDiff.comp (contDiff_id.sub contDiff_const))
  have hu' : u =ᶠ[𝓝 y] ψ ∘ A.X := by
    filter_upwards [isOpen_ball.eventually_mem hy'] with z hz
    simp only [Function.comp_apply, ψ, (A.graph z hz).2.2.2.2.2.1]
  change gapBaseGradient S ψ (A.X y) = _
  rw [← jo_tangent_expansion hn' he.1 ht hg]
  unfold higherLift higherAmbient
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := higher_chart_deriv hs hc hm (hψ.differentiable one_ne_zero _) hu' (A.Q (A.E i y))
  rw [he.2.2.2.2 i] at hd
  rw [← hd, higher_components_apply]

theorem lift_sub_smul (A : HigherFluxChart F S) (y : Plane) (X Y : Fin 2 → ℝ) (c : ℝ) :
    higherLift A.Q A.E y X - c • higherLift A.Q A.E y Y =
      higherLift A.Q A.E y (fun i => X i - c * Y i) := by
  simp only [higherLift, higherAmbient, higherComponents, Finset.smul_sum, smul_smul,
    ← Finset.sum_sub_distrib, ← sub_smul, mul_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_left_comm]

end RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
