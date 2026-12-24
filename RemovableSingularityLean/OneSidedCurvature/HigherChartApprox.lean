/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherChartTransport
import RemovableSingularityLean.OneSidedCurvature.HigherLiftLimit
import RemovableSingularityLean.OneSidedCurvature.HigherPowerApprox
import RemovableSingularityLean.OneSidedCurvature.HigherProjectedGradient

/-!
# Ambient approximation on a single curvature chart

§4. The very same logarithmic field used in the stationary
estimate gives the derivative of the weight in the stability test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature.HigherFluxChart

open Set Metric MeasureTheory Filter LocalGeometry
open scoped ENNReal ContDiff Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {S : Set E3}

theorem chart_approx (A : HigherFluxChart F S) (hs : embedded_surface S)
    {L : E3 → E3} (hL : ∀ᵐ z ∂(surfaceMeasure E3).restrict (S ∩ A.O), L z = A.L z)
    (α : ℝ) :
    let V := higherSurfaceV F S
    let μ := (surfaceMeasure E3).restrict (S ∩ A.O)
    ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      TendstoUniformlyOn ψ (fun z => V z ^ α) atTop (S ∩ A.O) ∧
      (∀ n, MemLp (fun z => gapBaseGradient S (ψ n) z - (α * V z ^ α) • L z) 2 μ) ∧
      Tendsto (fun n => eLpNorm (fun z =>
        gapBaseGradient S (ψ n) z - (α * V z ^ α) • L z) 2 μ) atTop (𝓝 0) := by
  intro V μ
  obtain ⟨u,hu,hφ,hv,hd⟩ := A.power_approx α
  let Z := fun y => higherLog (A.T y 0 0) (A.T y 0 1) (higherV (A.T y))
    (fun k => A.dT y k 0 0) (fun k => A.dT y k 0 1)
  let ψ := fun n z => u n (A.Q (z - A.x))
  refine ⟨ψ,hφ,hv,A.liftLp
    (Z := fun n y i => D (u n) y (e i) - α * V (A.X y) ^ α * Z y i)
    (G := fun n z => gapBaseGradient S (ψ n) z - (α * V z ^ α) • L z)
    (fun n i => (hd i).1 n) (fun i => (hd i).2) ?_⟩
  have hc (y) (hy : y ∈ ball 0 A.r) := (A.graph y (ball_subset_ball A.hrR.le hy)).1
  have hq (y) (hy : y ∈ ball 0 A.r) := (A.graph y (ball_subset_ball A.hrR.le hy)).2.2.2.2.2.1
  rw [A.image] at hL
  intro n
  filter_upwards [ae_restrict_mem measurableSet_ball,
    (higher_ae_image_iff hc hq (fun z => L z = A.L z)).mp hL] with y hy he
  rw [he, A.projected_gradient hs hy ((hu n).of_le (by simp))]
  unfold HigherFluxChart.L
  rw [hq y hy]
  exact A.lift_sub_smul y _ (Z y) _

end RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
