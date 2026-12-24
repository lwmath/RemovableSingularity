/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteChartEnergy
public import RemovableSingularityLean.RemovalCriteria.WhiteChartFlow
public import RemovableSingularityLean.RemovalCriteria.WhiteChartDilation
public import RemovableSingularityLean.LocalGeometry.ChartScaleStationary

/-!
# Stationarity across the point in a neighborhood on the original manifold

§2 and §3. Push the test field into the chart and use the exact
energy of its flow to recover the original test. This argument also applies
to a test of the second variation supported inside the chart.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Metric Filter Topology Bundle Manifold LocalGeometry
open scoped ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N} {t : ℝ}

theorem white_chart_test {V : Set E3} {test : (ℝ → ℝ) → Prop}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hG : elliptic_integrand G)
    (h : variation_test (fun y v => chartIntegrand e G (y, v)) (e '' (S ∩ e.source)) V test) :
    variation_test G S (e.source ∩ e ⁻¹' V) test := by
  intro X hx W ho hc hw hs
  have hw' : closure W ⊆ e.source := hw.trans inter_subset_left
  have hW : W ⊆ e.source := subset_closure.trans hw'
  have ht : e '' W ⊆ e.target := (image_mono hW).trans e.mapsTo.image_subset
  have hco := hc.image_of_continuousOn (e.continuousOn.mono hw')
  have hcl : closure (e '' W) ⊆ e '' closure W :=
    closure_minimal (image_mono subset_closure) hco.isClosed
  have hsub : closure (e '' W) ⊆ V := by
    refine hcl.trans ?_
    rintro _ ⟨x, hxc, rfl⟩
    exact (hw hxc).2
  obtain ⟨Y, hy, hsy, hYX⟩ := white_chart_field he hx hc hw' hs
  have ho' := e.isOpen_image_of_subset_source ho hW
  obtain ⟨ε, Ψ, a, hε, h0, hf, ha, htest⟩ :=
    h Y hy (e '' W) ho' (hco.of_isClosed_subset isClosed_closure hcl) hsub hsy
  obtain ⟨Φ, hΦ, hflow, him⟩ := white_chart_flow he hy (hsy.trans ht) (hs.trans hW) hYX h0 hf
  refine ⟨ε, Φ, a, hε, hΦ, hflow, ?_, htest⟩
  intro s htime
  have henergy := ha s htime
  rw [him s htime S] at henergy
  have hback := white_chart_energy (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG ht ho'.measurableSet henergy
  have heq : e.symm '' (e '' W) = W := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [e.left_inv (hW hy)]
    · exact fun hy => ⟨e x, mem_image_of_mem e hy, e.left_inv (hW hy)⟩
  rwa [heq] at hback

theorem white_chart_stationary
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hep : p ∈ e.source)
    (hG : elliptic_integrand G) (ht : 0 < t)
    (hp : proper_in S (Ω \ {p})) (hΩ : p ∈ Ω) (ha : p ∈ closure S)
    (h : let M := ((fun y : E3 => e p + t • y) ⁻¹' (e '' (S ∩ e.source))) ∩ B
      let F := fun y v => chartScale (chartIntegrand e G) (e p) t (y, v)
      stationary (N := E3) F (insert 0 M) B) :
    stationary G (closure S ∩ Ω) (e.source ∩ e ⁻¹' ball (e p) t) := by
  rw [closure_inter_eq_insert hp hΩ ha]
  apply white_chart_test he hG
  rw [insert_inter_of_mem hep, image_insert_eq]
  exact white_chart_dilation (F := fun y v => chartIntegrand e G (y, v)) ht h

end RemovableSingularityLean.RemovalCriteria
