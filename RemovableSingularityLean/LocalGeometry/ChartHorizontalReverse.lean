/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.LocalGeometry.ChartHorizontalBounds

/-!
# Ordered directional bounds from H2

Restrict the nine independent tuples of directions in H2 to one common
tuple. Positivity of every summand gives a bound for each of the nine
ordered partial derivatives.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open scoped Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

private theorem abs_terms_le {a b c d e f g h i B : ℝ}
    (hs : |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |i| ≤ B) :
    |a| ≤ B ∧ |b| ≤ B ∧ |c| ≤ B ∧ |d| ≤ B ∧ |e| ≤ B ∧ |f| ≤ B ∧ |g| ≤ B ∧
      |h| ≤ B ∧ |i| ≤ B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hs, abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d,
      abs_nonneg e, abs_nonneg f, abs_nonneg g, abs_nonneg h, abs_nonneg i]

private theorem SlotExpansion.norm_le {F : E3 × E3 → ℝ} {w : Fin 3 → E3}
    {f : SlotFunction E3} {k : ℕ} {m : Fin k → E3 × E3}
    (h : SlotExpansion F w f m) {x n : E3} {B : ℝ}
    (hF : ContDiffAt ℝ 3 F (x, n)) (hb : |f x n w| ≤ B) :
    ‖iteratedFDeriv ℝ k F (x, n) m‖ ≤ B := by
  rw [← h.1 (x, n) hF, Real.norm_eq_abs]
  exact hb

theorem ordered_mixed_of_mixed_derivatives_bounded {F : E3 × E3 → ℝ} {x n : E3} {B : ℝ}
    (hF : ContDiffAt ℝ 3 F (x, n))
    (hB : mixed_derivatives_bounded (N := E3) (fun y v => F (y, v)) x n B) :
    ∀ w : Fin 3 → E3, (∀ j, ‖w j‖ = 1) →
      ‖iteratedFDeriv ℝ 1 F (x, n) ![(w 0, 0)]‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 1 F (x, n) ![(0, w 0)]‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 F (x, n) ![(w 0, 0), (w 1, 0)]‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 F (x, n) ![(w 0, 0), (0, w 1)]‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 F (x, n) ![(0, w 0), (0, w 1)]‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 3 F (x, n) ![(w 0, 0), (w 1, 0), (w 2, 0)]‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 3 F (x, n) ![(w 0, 0), (w 1, 0), (0, w 2)]‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 3 F (x, n) ![(w 0, 0), (0, w 1), (0, w 2)]‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 3 F (x, n) ![(0, w 0), (0, w 1), (0, w 2)]‖ ≤ B := by
  intro w hw
  let W : Fin 9 → Fin 3 → TangentSpace I₃ x := fun _ => w
  have hW (i : Fin 9) (j : Fin 3) : ‖W i j‖ = 1 :=
    (norm_tangentSpace_vectorSpace (v := W i j)).trans (hw j)
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := abs_terms_le (hB W hW)
  have h := SlotExpansion.base F w
  exact ⟨(h.horizontal 0 (by decide)).norm_le hF h₀,
    (h.vertical 0 (by decide)).norm_le hF h₁,
    ((h.horizontal 1 (by decide)).horizontal 0 (by decide)).norm_le hF h₂,
    ((h.vertical 1 (by decide)).horizontal 0 (by decide)).norm_le hF h₃,
    ((h.vertical 1 (by decide)).vertical 0 (by decide)).norm_le hF h₄,
    (((h.horizontal 2 (by decide)).horizontal 1 (by decide)).horizontal 0
      (by decide)).norm_le hF h₅,
    (((h.vertical 2 (by decide)).horizontal 1 (by decide)).horizontal 0
      (by decide)).norm_le hF h₆,
    (((h.vertical 2 (by decide)).vertical 1 (by decide)).horizontal 0
      (by decide)).norm_le hF h₇,
    (((h.vertical 2 (by decide)).vertical 1 (by decide)).vertical 0
      (by decide)).norm_le hF h₈⟩

end RemovableSingularityLean.LocalGeometry

end
