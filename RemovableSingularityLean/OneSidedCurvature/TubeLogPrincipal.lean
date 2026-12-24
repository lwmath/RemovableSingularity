/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogAbsorb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lower bound for the principal logarithmic expression

§4. Write s for the squared regularized length. Combine
the two contractions with interpolation weight αη and keep half the
positive term for the errors from the weak product rule.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set

theorem tube_log_principal {a c C α : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hC : 0 < C) (hα : α ∈ Ioc (0 : ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {η f H q D Z X : ℝ},
      let s := q + H ^ 2
      let u := f + H
      let δ := C * u * (1 + (D + u)) * (D + u)
      η ∈ Ioo (0 : ℝ) 1 → f ∈ Icc (0 : ℝ) 1 → H ∈ Ioc (0 : ℝ) 1 →
      a * f ^ 2 ≤ q → 0 ≤ D →
      c * D ^ 2 - δ ≤ Z → 2 * X ≤ Z * q + δ * f ^ 2 →
      α * c / 2 * η ^ 2 * D ^ 2 / s - B * (1 + D ^ 2) ≤
        η * (Z / s - (2 - 2 * (α * η)) * X / s ^ 2) := by
  have hα₀ := hα.1
  obtain ⟨B,hB,habs⟩ := tube_log_absorb (by positivity : 0 < (1 + 1 / a) * C)
    (by positivity : 0 < 2 * (1 / a + 1)) (by positivity : 0 < α * c / 2)
  refine ⟨B,hB,?_⟩
  intro η f H q D Z X s u δ hη hf hH hq hD hz hx
  have hq₀ := (by positivity : 0 ≤ a * f ^ 2).trans hq
  have hH₀ := hH.1
  have hs : 0 < s := by unfold s; positivity
  have hqs : q ≤ s := le_add_of_nonneg_right (sq_nonneg _)
  have hu : u ∈ Icc (0 : ℝ) 2 := ⟨add_nonneg hf.1 hH₀.le,by unfold u; linarith [hf.2,hH.2]⟩
  have hu₀ := hu.1
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hγ : α * η ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hα₀.le hη.1.le,(mul_le_of_le_one_left hη.1.le hα.2).trans hη.2.le⟩
  have hi := tube_log_interpolate ha hc hs ⟨hq₀,hqs⟩ (hq.trans hqs) hγ hδ hz hx
  have hku : u ^ 2 ≤ 2 * (1 / a + 1) * s := by
    have hh : f ^ 2 ≤ 1 / a * s := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀' ha]
      exact hq.trans hqs
    have hh' : H ^ 2 ≤ s := le_add_of_nonneg_left hq₀
    unfold u
    linarith only [hh,hh',sq_nonneg (f - H)]
  have he := habs ⟨hη.1.le,hη.2.le⟩ hs hu hku hD
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi hη.1.le)
  unfold δ
  field_simp at he ⊢
  linarith only [he]

end RemovableSingularityLean.OneSidedCurvature
