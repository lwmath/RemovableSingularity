/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulling the first residual back to radial measure

§7. The square of the change of scale
converts the annular residual into the scalar in the edge estimate.
The cutoff may meet the support of only part of the annulus.
-/

public section

namespace RemovableSingularityLean.Weights

open Real MeasureTheory Set LocalGeometry OneSidedCurvature
open scoped ContDiff

local notation "μ" => surfaceMeasure E3

theorem band_moment_residual_area {U V : Set E3} {R η t : ℝ} {χ W w s : E3 → ℝ}
    (φ : ℝ → ℝ) (r : E3 → ℝ) (hR : 0 < R) (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hx : ∀ x ∈ U, 0 < ‖x‖) (hW : ∀ x ∈ U, 0 < W x)
    (hz : ∀ y ∈ V, R • y ∉ U → χ y = 0) :
    let a := fun x : E3 => R⁻¹ • x
    let u := fun x => V.indicator χ (a x)
    let ψ := bandPsi φ η t
    let f := fun y => χ y * √(w y * ψ (s y))
    let g := fun x => u x^2 * W x * ψ (s (a x)) * |(‖x‖/R)^2 * r (a x)|
    (∀ x ∈ U, u x ≠ 0 → w (a x) = W x) →
    IntegrableOn (fun y => f y^2 * |r y|) V μ →
      IntegrableOn g U radialMeasure ∧
        (∫ x in U, g x ∂radialMeasure) = ∫ y in V, f y^2 * |r y| ∂μ := by
  intro a u ψ f g hw hi
  refine band_moment_area hR hu hv hx hi ?_ ?_
  · intro y hy h
    simp [f,hz y hy h]
  intro x h
  by_cases h' : a x ∈ V
  · have he : u x = χ (a x) := indicator_of_mem h' _
    change g x = (‖x‖/R)^2 * V.indicator (fun y => f y^2 * |r y|) (a x)
    rw [indicator_of_mem h']
    by_cases hz' : u x = 0
    · simp [g,f,← he,hz']
    unfold g f
    rw [mul_pow (χ _),hw x h hz',sq_sqrt (mul_pos (hW x h)
      (show 0 < ψ (s (a x)) from exp_pos _)).le,he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    ring
  simp [g,u,a,show R⁻¹ • x ∉ V from h']

/-- Fix the requested tolerance t and the profile exponent before
choosing the tolerances of the mixed and exceptional terms. The
exceptional coefficient H can depend on the terminal exponent. -/
theorem band_moment_residual_budget {η t A H : ℝ} (hη : 0 < η) (ht : 0 < t)
    (hA : 0 < A) (hH : 0 ≤ H) :
    let L := exp (η*A)
    ∃ τ : ℝ, 0 < τ ∧ ∀ {a b d m r : ℝ},
      0 ≤ d → 0 ≤ m → d ≤ A^2*L*m →
      a ≤ τ*(d+1) → b ≤ τ → r ≤ 2*τ →
      L * (r*d + H*b + a) ≤ t*η^2*m + 1 := by
  intro L
  have hL : 0 < L := exp_pos _
  let τ := min (t*η^2/(3*A^2*L^2)) (1/(L*(H+1)))
  have hτ : 0 < τ := by unfold τ; positivity
  have h₁ : τ*(3*A^2*L^2) ≤ t*η^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : τ*(L*(H+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨τ,hτ,?_⟩
  intro a b d m r hd hm hc ha hb hr
  have h : r*d + H*b + a ≤ 3*τ*(A^2*L*m) + τ*(H+1) := by
    linarith only [mul_le_mul_of_nonneg_right hr hd,mul_le_mul_of_nonneg_left hb hH,
      ha,mul_le_mul_of_nonneg_left hc hτ.le]
  linarith only [mul_le_mul_of_nonneg_left h hL.le,mul_le_mul_of_nonneg_right h₁ hm,h₂]

end RemovableSingularityLean.Weights