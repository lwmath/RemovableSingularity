/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOPotential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coercivity from the nonnegative Jacobi form

§2. This implication isolates the estimate on a single
test. Nonnegativity of the displayed quadratic form is explicit.
The separate passage from the flow second variation to this form
for Lipschitz tests is outside the implication.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "D" => fderiv ℝ

/-- Absorb the horizontal part of the potential in the Jacobi form.
The measure may in particular be a surface area measure. -/
theorem jo_coercive_of_form {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {F : E3 → E3 → ℝ}
    {X N : Y → E3} {e A : Y → Fin 2 → E3}
    (hc : ∀ᵐ y ∂μ, ContDiffAt ℝ 3 (Function.uncurry F) (X y, N y))
    (h₂ : ∀ᵐ y ∂μ, ‖D (D (Function.uncurry F)) (X y, N y)‖ ≤ L)
    (h₃ : ∀ᵐ y ∂μ, ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (X y, N y)‖ ≤ L)
    (hell : ∀ᵐ y ∂μ, ∀ v, ⟪N y, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ joP F (X y, N y) v v)
    (hn : ∀ᵐ y ∂μ, ‖N y‖ = 1) (he : ∀ᵐ y ∂μ, Orthonormal ℝ (e y))
    (ha : ∀ᵐ y ∂μ, ∀ i, ⟪N y, A y i⟫ = 0)
    (φ : Y → ℝ) (g : Y → E3) :
    let Q := fun y => joP F (X y,N y) (g y) (g y) -
      joQ F (X y,N y) (e y) (A y) * φ y ^ 2
    let W := fun y => (∑ i, ‖A y i‖ ^ 2) * φ y ^ 2
    let E := fun y => ‖g y‖ ^ 2 + φ y ^ 2
    Integrable Q μ → Integrable W μ → Integrable E μ →
    0 ≤ (∫ y, Q y ∂μ) →
    (∫ y, W y ∂μ) ≤ ((L ^ 2 / l + 3 * L) / (l / 2)) * ∫ y, E y ∂μ := by
  intro Q W E hi hW hE hQ
  let C := L ^ 2 / l + 3 * L
  have hC : L ≤ C := by
    unfold C
    linarith [show 0 ≤ L ^ 2 / l by positivity]
  have hpoint : ∀ᵐ y ∂μ, Q y + l / 2 * W y ≤ C * E y := by
    filter_upwards [hc, h₂, h₃, hell, hn, he, ha] with y hc' h₂' h₃' hell' hn' he' ha'
    have hq := (joQ_bounds hc' h₂' h₃' hl hell' hn' he' ha').1
    have hp := (le_abs_self _).trans (joP_bound hc' h₂' (g y) (g y))
    unfold Q W E C
    unfold C at hC
    linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (φ y)),
      hp, mul_le_mul_of_nonneg_right hC (sq_nonneg ‖g y‖)]
  have h := integral_mono_ae (hi.add (hW.const_mul (l/2))) (hE.const_mul C) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add hi (hW.const_mul (l/2)), integral_const_mul, integral_const_mul] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hl)]
  change _ ≤ C * _
  linarith

end RemovableSingularityLean.LocalGeometry
