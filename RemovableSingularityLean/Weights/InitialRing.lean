/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialComparable
public import RemovableSingularityLean.RemovalCriteria.GrowthAnnulusArea
import Mathlib.Tactic.Linarith

/-!
# Weighting the inverse moment on a single annulus

§6. Apply the unweighted estimate at half the outer radius.
The loss in changing the weight is independent of the moment and
of the annulus. All integrals here are with respect to surface area.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal

theorem initial_narrow_wide (j : ℕ) : growthAnnulus j ⊆ initialWide j := by
  intro x hx
  have hr : 0 < growthRadius j := exp_pos _
  exact ⟨by linarith only [hx.1,hr],by linarith only [hx.2,hr]⟩

theorem initial_ring {S : Set E3} {α ε C : ℝ} {j : ℕ} (hm : MeasurableSet S)
    (ha : α ∈ Icc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1) (M : ℝ)
    (f : E3 → ℝ≥0∞)
    (h : (∫⁻ x in S ∩ growthAnnulus j, f x ∂μ) ≤ E C * μ (S ∩ initialWide j)) :
    (∫⁻ x in S ∩ growthAnnulus j, E (initialKernel α ε M x) * f x ∂μ) ≤
      E (exp 10) * E C * E (exp 10) *
        (∫⁻ x in S ∩ initialWide j, E (initialKernel α ε M x) ∂μ) := by
  obtain ⟨c,hc,hcomp⟩ := initial_comparable ha he M j
  have hn : MeasurableSet (growthAnnulus j) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hlo : E c * μ (S ∩ initialWide j) ≤ E (exp 10) *
      (∫⁻ x in S ∩ initialWide j, E (initialKernel α ε M x) ∂μ) := by
    rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (hm.inter (initial_wide_measurable j))
    intro x hx
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (hcomp x hx.2).2
  calc
    _ ≤ ∫⁻ x in S ∩ growthAnnulus j, E (exp 10 * c) * f x ∂μ := by
      apply setLIntegral_mono' (hm.inter hn)
      intro x hx
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (hcomp x (initial_narrow_wide j hx.2)).1) _
    _ ≤ E (exp 10 * c) * (E C * μ (S ∩ initialWide j)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right h _
    _ = E (exp 10) * E C * (E c * μ (S ∩ initialWide j)) := by
      rw [ENNReal.ofReal_mul (exp_pos _).le]
      ac_rfl
    _ ≤ _ := by
      rw [mul_assoc (E (exp 10) * E C)]
      exact mul_le_mul_right hlo _

end RemovableSingularityLean.Weights
