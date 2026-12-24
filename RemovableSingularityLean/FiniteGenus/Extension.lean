/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CountRadial

/-!
# Extension under the local finite genus hypothesis

§1 and §3. Use the same embedded disk for every exponent
strictly between zero and one. The seven classical results are explicit
parameters. This is the conditional application to Theorem 1.2.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem finite_genus_extension
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    (hcircle : compact_curve_formula) (hcollar : signed_bicollar)
    (hclass : compact_surface_formula) (hph : outward_index_formula) :
    ∀ {N : Type*} [EMetricSpace N] [SecondCountableTopology N]
      [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
      [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
      [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
      [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
      (G : (x : N) → TangentSpace I₃ x → ℝ), elliptic_integrand G →
      ∀ (U : Set N) (p : N) (S : Set N), IsOpen U → p ∈ U →
        embedded_surface S → proper_in S (U \ {p}) →
        stationary G S (U \ {p}) → p ∈ closure S →
        (∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ finite_genus (S ∩ (W \ {p}))) →
        embedded_surface (closure S ∩ U) ∧ stationary G (closure S ∩ U) U ∧
        (∃ (O : Set N) (r : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (n : E3) (u : Plane → ℝ),
          let e := chartAt E3 p
          let D := Metric.ball (0 : Plane) r
          IsOpen O ∧ p ∈ O ∧ O ⊆ U ∩ e.source ∧ 0 < r ∧
          ‖n‖ = 1 ∧ (∀ y, ⟪n, i y⟫ = 0) ∧ u 0 = 0 ∧
          e '' ((closure S ∩ U) ∩ O) = (fun y => e p + i y + u y • n) '' D ∧
          (∀ y ∈ D, ContDiffAt ℝ 2 u y) ∧
          ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ C : ℝ, 0 ≤ C ∧
            ∀ y ∈ D, ∀ z ∈ D,
              ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ) := by
  intro N _ _ _ _ _ _ _ _ _ G hG U p S ho hΩ hs hp hstat ha hgen
  have he : chartAt E3 p ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas p
  obtain ⟨_,r,hr,hget⟩ := radial_minima_of_disk_family hdir hext hsch hcircle hcollar hclass hph
    he (mem_chart_source E3 p) ho hΩ hG hs hp hstat hgen
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hfill,_⟩ := hget r hr le_rfl
  obtain ⟨_,_,h⟩ := hfill ha
  obtain ⟨b,n,_,_,hn,_,_,_,_,v,_,_,_,_,_,_,_,hextend,hstationary,hgraph,_⟩ :=
    (h 1 one_pos).exists
  obtain ⟨O,d,i,hO,hpO,hinc,hd,_,hi,hzero,heq,hc,hγ⟩ := hgraph
  exact ⟨hextend,hstationary,O,d,i,n,
    (fun y : Plane => (r * b) * (v 0 ∘ i) ((r * b)⁻¹ • y)),
    hO,hpO,hinc,hd,hn,hi,hzero,heq,hc,hγ⟩

end RemovableSingularityLean.FiniteGenus
