/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVArea
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Choosing a reference value for the test on a disk

§5. The integrated error along the first half of each
chord controls the reverse error for at least one endpoint. The two
halves then give a single reference value throughout the disk.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure Plane
local notation "D" => fderiv ℝ

attribute [local instance] sv_plane_haar

theorem flux_half_average {R : ℝ} (hR : 0 < R) {C : ℝ≥0∞}
    {g : Plane → Plane → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (h : ∀ z ∈ ball (0:Plane) R, (∫⁻ x in ball 0 R, g x z ∂μ) ≤ C) :
    ∃ z ∈ ball (0:Plane) R, (∫⁻ x in ball 0 R, g z x ∂μ) ≤ C := by
  let B := ball (0:Plane) R
  let ν := (μ).restrict B
  have hm : MeasurableSet B := measurableSet_ball
  by_cases ht : C = ⊤
  · exact ⟨0,mem_ball_self hR,le_top.trans_eq ht.symm⟩
  have hν : ν ≠ 0 := by
    rw [Ne,← Measure.measure_univ_eq_zero,Measure.restrict_apply_univ]
    exact (measure_ball_pos _ _ hR).ne'
  have he : (∫⁻ z, ∫⁻ x, g z x ∂ν ∂ν) ≤ ∫⁻ _ : Plane, C ∂ν := by
    rw [lintegral_lintegral_swap (f := g) hg.aemeasurable]
    exact setLIntegral_mono' hm h
  have hf : (∫⁻ _ : Plane, C ∂ν) ≠ ⊤ := by
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ht measure_ball_lt_top.ne
  by_contra! hno
  exact he.not_gt (lintegral_strict_mono hν hg.lintegral_prod_right'.aemeasurable hf
    ((ae_restrict_mem hm).mono fun z hz => hno z hz))

end RemovableSingularityLean.IntrinsicFlux
