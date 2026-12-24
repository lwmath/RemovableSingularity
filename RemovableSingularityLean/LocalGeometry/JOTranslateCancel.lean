/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Cancellation of the reciprocal-frame derivatives

§2. The two Christoffel terms from differentiating the
reciprocal frame cancel against the derivative of the area and the
derivative of the tangential components of the translation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry


/-- Scalar cancellation, with G(i,j,k) pairing the j-th reciprocal
vector with the mixed coordinate derivative along i,k. -/
theorem jo_translate_cancel
    (ρ p u H : ℝ) (W dp dH : Fin 2 → ℝ) (M C : Fin 2 → Fin 2 → ℝ)
    (G V : Fin 2 → Fin 2 → Fin 2 → ℝ) (hs : ∀ i j k, G i j k = G k j i)
    (hH : H + ∑ i, M i i = 0) :
    let s := fun j => ρ * p * W j
    let ds := fun i j =>
      (ρ * (∑ k, G i k k) * p + ρ * dp i) * W j +
        ρ * p * (-(∑ k, G i j k * W k) - C i j * u)
    let L := fun k j i m => ds k j * M i m +
      s j * (V k i m - ∑ l, G k i l * M l m)
    (∑ j, (ds j j * H + s j * dH j + ∑ i, (L j j i i - L i j i j))) =
      ρ * p * (∑ j, W j * (dH j + ∑ i, (V j i i - V i i j))) +
      ρ * p * u * (∑ i, ∑ j, C i j * M i j) -
      ρ * (∑ i, dp i * ∑ j, W j * M i j) := by
  intro s ds L
  have hh : H = -(∑ i, M i i) := eq_neg_of_add_eq_zero_left hH
  simp only [s, ds, L, hh, Fin.sum_univ_two, hs 1 0 0, hs 1 1 0]
  ring

end RemovableSingularityLean.LocalGeometry
