/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartStationary
public import RemovableSingularityLean.LocalGeometry.ChartDilationFlow
public import RemovableSingularityLean.LocalGeometry.ChartScale

/-!
# Rescaled chart variation tests

§2. Use the actual preimages of the coordinate surfaces
and stationarity domains. The witnesses for the dilation are obtained
from the Riemannian variation, with no stationarity input in coordinates.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Manifold MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {t : ℝ}

private theorem chart_dilation_surjective (x₀ : E3) (ht : 0 < t) :
    Function.Surjective (fun y : E3 => x₀ + t • y) := by
  intro x
  exact ⟨t⁻¹ • (x - x₀), by simp only [smul_inv_smul₀ ht.ne', add_sub_cancel]⟩

/-- Move a stationary surface to coordinates centered at any coordinate
point and at any positive scale. -/
theorem chartScale_stationary (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (h : stationary G S Ω) (x₀ : E3) (ht : 0 < t) :
    let a := fun y : E3 => x₀ + t • y
    stationary (fun y v => chartScale (chartIntegrand e G) x₀ t (y, v))
      (a ⁻¹' (e '' (S ∩ e.source))) (a ⁻¹' (e '' (e.source ∩ Ω))) := by
  intro a
  apply stationary_chart_dilation (G := fun y v => chartIntegrand e G (y, v)) (x₀ := x₀) ht
  have ha : Function.Surjective a := chart_dilation_surjective x₀ ht
  rw [Set.image_preimage_eq _ ha, Set.image_preimage_eq _ ha]
  exact chart_stationary he hG h

/-- The nonnegative second variation transports under the same change. -/
theorem chartScale_stable (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (h : stable G S Ω) (x₀ : E3) (ht : 0 < t) :
    let a := fun y : E3 => x₀ + t • y
    stable (fun y v => chartScale (chartIntegrand e G) x₀ t (y, v))
      (a ⁻¹' (e '' (S ∩ e.source))) (a ⁻¹' (e '' (e.source ∩ Ω))) := by
  intro a
  apply stable_chart_dilation (G := fun y v => chartIntegrand e G (y, v)) (x₀ := x₀) ht
  have ha : Function.Surjective a := chart_dilation_surjective x₀ ht
  rw [Set.image_preimage_eq _ ha, Set.image_preimage_eq _ ha]
  exact chart_stable he hG h

end RemovableSingularityLean.LocalGeometry
