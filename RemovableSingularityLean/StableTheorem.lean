/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.StableExtension

public section

namespace RemovableSingularityLean

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry RemovalCriteria
open OneSidedCurvature StableRemoval
open scoped ENNReal RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem main
    (hdir : diskDirichletL4) (hext : diskExtension) (hsch : diskSchauder)
    (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack) :
    ∀ {N : Type*} [EMetricSpace N] [SecondCountableTopology N]
      [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
      [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
      [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
      [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
      (G : (x : N) → TangentSpace I₃ x → ℝ), elliptic_integrand G →
      ∀ (U : Set N) (p : N) (S : Set N), IsOpen U → p ∈ U →
        embedded_surface S → proper_in S (U \ {p}) →
        stationary G S (U \ {p}) → p ∈ closure S →
        (∃ W : Set N, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ stable G S (W \ {p})) →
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
              ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * dist y z ^ γ) ∧
        ∀ V : Set N, IsOpen V → V ⊆ U → stable G S (V \ {p}) →
          stable G (closure S ∩ U) V :=
  @stable_extension hdir hext hsch hN hW

end RemovableSingularityLean
