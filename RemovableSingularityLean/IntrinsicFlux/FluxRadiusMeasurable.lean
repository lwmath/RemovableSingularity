/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Measurability of the weighted radius error

The two vector fields are continuous on a measurable subset of the
nonzero set of the test. Extending the weighted error by zero from
this subset leaves its value unchanged almost everywhere.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry

theorem flux_radius_measurable {S Ω : Set E3} {f : E3 → ℝ} {Y Z : E3 → E3}
    (hs : embedded_surface S) (hΩ : MeasurableSet Ω) (hf : LocallyLipschitzOn S f)
    (h : ∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 →
      ContinuousWithinAt Y S x ∧ ContinuousWithinAt Z S x) :
    AEMeasurable (fun x => f x ^ 2 * ‖Y x - Ω.indicator Z x‖ ^ 2)
      ((surfaceMeasure E3).restrict S) := by
  let μ := (surfaceMeasure E3).restrict S
  let F := fun x => f x ^ 2 * ‖Y x - Ω.indicator Z x‖ ^ 2
  have hS := measurableSet_gap_surface hs
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let G := (f ⁻¹' ({0}ᶜ : Set ℝ) ∩ S) \ N
  have hG : MeasurableSet G := by
    obtain ⟨U,hU,hu⟩ := continuousOn_iff'.mp hf.continuousOn ({0}ᶜ : Set ℝ)
      isClosed_singleton.isOpen_compl
    unfold G
    rw [hu]
    exact (hU.measurableSet.inter hS).diff hm
  have hsub : G ⊆ S := fun _ hx => hx.1.2
  have hc (x) (hx : x ∈ G) : ContinuousWithinAt Y S x ∧ ContinuousWithinAt Z S x := by
    by_contra hn
    exact hx.2 (hN fun hh => hn (hh hx.1.1))
  have hY : ContinuousOn Y G := fun x hx => (hc x hx).1.mono hsub
  have hZ : ContinuousOn Z G := fun x hx => (hc x hx).2.mono hsub
  have hF : AEMeasurable F (μ.restrict G) :=
    (((hf.continuousOn.mono hsub).aemeasurable hG).pow_const 2).mul
      (((hY.aemeasurable hG).sub ((hZ.aemeasurable hG).indicator hΩ)).norm.pow_const 2)
  refine ((aemeasurable_indicator_iff hG).mpr hF).congr ?_
  have hne : ∀ᵐ x ∂μ, x ∉ N := ae_iff.mpr (by simpa using hz)
  filter_upwards [ae_restrict_mem hS, hne] with x hx hx'
  by_cases hx₀ : f x = 0
  · simp [G, F, hx₀]
  exact indicator_of_mem (show x ∈ G from ⟨⟨hx₀,hx⟩,hx'⟩) F

end RemovableSingularityLean.IntrinsicFlux
