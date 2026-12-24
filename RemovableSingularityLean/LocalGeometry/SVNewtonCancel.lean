/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Cancellation in the Newton tensor flux

§2. The coordinate derivatives of the area and of
the two reciprocal frames cancel by symmetry of the second
derivative of the immersion.
-/

public section

namespace RemovableSingularityLean.LocalGeometry


/-- Scalar expansion of the weak Newton divergence. The coefficients M
are the shape in the coordinate frame, and V differentiates the covector
with the reciprocal vector fixed. -/
theorem sv_newton_cancel (ρ p u : ℝ) (W dp : Fin 2 → ℝ)
    (M V : Fin 2 → Fin 2 → ℝ) (G : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hs : ∀ i j k, G i j k = G k j i) :
    let H := ∑ i, M i i
    let s := fun j => ρ * p * W j
    let ds := fun i j =>
      (ρ * (∑ k, G i k k) * p + ρ * dp i) * W j +
        ρ * p * (V i j - (∑ k, G i j k * W k) - M j i * u)
    let L := fun k j i m => ds k j * M i m - s j * (∑ l, G k i l * M l m)
    (∑ j, ∑ i, (L j j i i - L i j i j)) =
      ρ * (H * (∑ i, dp i * W i) - (∑ i, dp i * ∑ j, M i j * W j) +
        p * (H * (∑ i, V i i) - (∑ i, ∑ j, M i j * V i j) -
          (H ^ 2 - ∑ i, ∑ j, M j i * M i j) * u)) := by
  intro H s ds L
  simp only [H, s, ds, L, Fin.sum_univ_two, hs 1 0 0, hs 1 1 0]
  ring

end RemovableSingularityLean.LocalGeometry
