/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The final contraction with accumulated errors

§7. The operator error and terminal term at each step
are measured in the final norm. Only their sum enters the bound.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Weights Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α c ζ r : ℝ} {Γ X : E} {N : ℕ}

theorem radial_contraction {Z I Y R : ℕ → E} {δ : ℕ → ℝ} {a : ℝ}
    (ha : 0 ≤ α) (hc : 0 ≤ c) (hu : c ≤ 1) (hz : 0 ≤ ζ) (hr : 0 ≤ r)
    (hmargin : α * exp (ζ*N*c) ≤ a) (ha' : a < 1)
    (hd : ∀ i < N, 0 ≤ δ i)
    (hrec : ∀ i < N, Z (i+1) = Z i - c • I i +
      (c * bandExponent α c i) • Y i + R i)
    (hop : ∀ i < N, ‖Z i - c • I i‖ + ‖R i‖ ≤ (1+c*ζ)*‖Z i‖ + δ i)
    (hgap : ∀ i < N, ‖Y i‖ ^ 2 ≤ ⟪Γ,Y i⟫ + r ^ 2)
    (hid : Γ = Z N + bandExponent α c N • X) :
    let θ := bandExponent α c N
    let d := exp (ζ*N*c) * (‖Z 0‖ + (∑ i ∈ Finset.range N, δ i) + α*r)
    ‖Z N‖ ≤ a * ‖Γ‖ + d ∧ ‖Γ‖ ≤ (θ * ‖X‖ + d) / (1-a) ∧
    ∀ b : ℝ, 0 < θ → 0 < b → b ≤ ‖X‖ → d ^ 2 ≤ (1-a) * (θ ^ 2 * b ^ 2 / 2) →
      b ^ 2 / 4 * θ ≤ ⟪Γ,X⟫ := by
  intro θ d
  have ht : 0 ≤ θ := mul_nonneg ha (pow_nonneg (sub_nonneg.mpr hu) _)
  have he := exp_pos (ζ*N*c)
  have h₁ : ‖Z N‖ ≤ a * ‖Γ‖ + d := by
    refine (radial_iteration ha hc hu hz hr hd hrec hop hgap).trans ?_
    have hl := mul_nonneg he.le (mul_nonneg ht (add_nonneg (norm_nonneg Γ) hr))
    unfold d
    unfold θ at hl
    linarith only [hl,mul_le_mul_of_nonneg_right hmargin (norm_nonneg Γ)]
  have h₂ : ‖Γ - θ • X‖ ≤ a * ‖Γ‖ + d := by
    rw [show Γ - θ • X = Z N from sub_eq_of_eq_add hid]
    exact h₁
  refine ⟨h₁,radial_field_bound ha' ht h₂,?_⟩
  intro b hθ hb hx he'
  exact radial_pairing_lower ((mul_nonneg ha he.le).trans hmargin) ha' hθ hb hx h₂ he'

end RemovableSingularityLean.StableRemoval
