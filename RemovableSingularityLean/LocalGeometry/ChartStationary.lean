/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartEnergy
public import RemovableSingularityLean.LocalGeometry.ChartFlow

/-!
# Stationarity in Euclidean coordinates

§2. Preserve the entire energy germ by transporting each
compactly supported field, its flow, and every localized deformed area.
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
  {S Ω : Set N}

/-- The same energy function witnesses the variation condition in coordinates. -/
theorem chart_variation_test {test : (ℝ → ℝ) → Prop}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hG : elliptic_integrand G)
    (h : variation_test G S Ω test) :
    variation_test (fun y v => chartIntegrand e G (y, v)) (e '' (S ∩ e.source))
      (e '' (e.source ∩ Ω)) test := by
  refine variation_test_chart (F := chartIntegrand e G) he h ?_
  intro T W a ho _ hw ha
  rw [e.image_source_inter_eq'] at hw
  exact chart_has_energy (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG (subset_closure.trans (hw.trans inter_subset_left))
    ho.measurableSet ha

/-- Stationarity for the Euclidean anisotropy on the chart domain. -/
theorem chart_stationary (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (h : stationary G S Ω) :
    stationary (fun y v => chartIntegrand e G (y, v)) (e '' (S ∩ e.source))
      (e '' (e.source ∩ Ω)) :=
  chart_variation_test he hG h

/-- The nonnegative second variation transports on the very same domain. -/
theorem chart_stable (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (h : stable G S Ω) :
    stable (fun y v => chartIntegrand e G (y, v)) (e '' (S ∩ e.source))
      (e '' (e.source ∩ Ω)) :=
  chart_variation_test he hG h

end RemovableSingularityLean.LocalGeometry
