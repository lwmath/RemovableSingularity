/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassDistributionOn

/-!
# Inverse moments for the fixed cap

§4. Integrate the distribution bound on dyadic layers.
The threshold and constants precede the surface and measure. Measurable
supersets of the tails suffice for the upper estimate.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal

theorem mass_distribution {p q a C : ℝ} (hp : 0 < p) (hpq : p < q) (ha : 0 < a) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S D : Set E3} {d : ℝ} {μ : Measure E3} {M : ℝ≥0∞},
      embedded_surface S → 0 < d → D ⊆ S → μ D ≤ M →
      (∀ t ∈ Ioc 0 a, μ {x ∈ D | cappedRadius S d x < t} ≤ ENNReal.ofReal (C * t ^ q) * M) →
      (∫⁻ x in D, ENNReal.ofReal (cappedRadius S d x ^ (-p)) ∂μ) ≤ ENNReal.ofReal B * M := by
  obtain ⟨B,hB,h⟩ := mass_distribution_on hp hpq ha hC
  refine ⟨B,hB,?_⟩
  intro S D d μ M hs hd hsub hm htail
  exact h (r := cappedRadius S d) (fun _ hx => cappedRadius_pos hs hd (hsub hx)) hm htail

end RemovableSingularityLean.OneSidedCurvature
