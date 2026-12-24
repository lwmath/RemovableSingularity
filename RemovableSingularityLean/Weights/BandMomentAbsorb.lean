/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorption in the first test

§7. Here Z and X are the squared norms,
P is the pairing and D is the norm of the difference. The tolerance
is chosen before the terminal exponent and the moment budget.
-/

public section

namespace RemovableSingularityLean.Weights

open Real

variable {α β a δ η L C B M T Z X P D : ℝ}

/-- The two positive coefficients determining the tolerance at §7. -/
theorem band_moment_tolerance (hα : 0 < α) (hα' : α < 1) (ha : 0 < a) :
    ∃ β δ : ℝ, α < β ∧ β < 1 ∧ 0 < δ ∧
      4 * δ < min (1 - β^2) (a / 2) / 2 := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between hα'
  have hg : 0 < min (1 - β^2) (a / 2) :=
    lt_min (sub_pos.mpr (by nlinarith only [hα.trans hβ,hβ'])) (half_pos ha)
  exact ⟨β, min (1 - β^2) (a / 2) / 16, hβ, hβ', by positivity, by linarith only [hg]⟩

/-- Use a quarter of the tolerance in the flux pairing and reserve the rest
for the error in the lower bound for the squared norm of X. -/
theorem band_moment_square (hB : 0 ≤ B) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hsmall : L * η^2 ≤ δ) (hid : D^2 = Z + X - 2*P)
    (hsign : 3/4 * X + a*η*T ≤ P + δ/4 * (B + η^2*M) + C)
    (hlower : a*η^2*M ≤ X + L*η^2 * (B + η^2*M) + C) :
    D^2 + a/2 * η^2*M + 2*a*η*T ≤ Z + δ * (B + η^2*M) + 3*C := by
  have he : 0 ≤ B + η^2*M := by positivity
  linarith only [hid, hsign, hlower, mul_le_mul_of_nonneg_right hsmall he, hC]

/-- Apply Young's inequality to the leading term of the separation test.
Keep the interface term on the left through absorption. -/
theorem band_moment_absorb (hB : 0 ≤ B) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hη : 0 < η) (hδ : 0 < δ) (hg : 4 * δ < min (1 - β^2) (a / 2) / 2)
    (hZ : Z ≤ β^2*B + δ * (B + η^2*M) + C)
    (hsq : D^2 + a/2 * η^2*M + 2*a*η*T ≤ Z + δ * (B + η^2*M) + 3*C)
    (htest : B ≤ √B * D + δ * (B + η^2*M + η*T) + C) :
    B + η^2*M + η*T ≤ 12*C / min (1 - β^2) (a / 2) ∧
      M ≤ 12*C / min (1 - β^2) (a / 2) / η^2 := by
  let g := min (1 - β^2) (a / 2)
  have hg' : 0 < g := by unfold g; linarith only [hδ,hg]
  have h₁ : g ≤ 1 - β^2 := min_le_left _ _
  have h₂ : g ≤ a/2 := min_le_right _ _
  have h₃ : g ≤ 2*a := by linarith only [h₂,hg']
  have hy : 2 * √B * D ≤ B + D^2 := by
    linarith only [sq_nonneg (√B - D),sq_sqrt hB]
  have hm : 0 ≤ η^2*M := by positivity
  have ht : 0 ≤ η*T := by positivity
  have hsum : (1 - β^2)*B + a/2 * η^2*M + 2*a*η*T ≤
      4*δ * (B + η^2*M + η*T) + 6*C := by
    linarith only [hZ,hsq,htest,hy,mul_nonneg hδ.le ht]
  have he : B + η^2*M + η*T ≤ 12*C / g := by
    apply (le_div_iff₀ hg').mpr
    have hε : 4 * δ ≤ g / 2 := hg.le
    linarith only [hsum,mul_le_mul_of_nonneg_right h₁ hB,
      mul_le_mul_of_nonneg_right h₂ hm,mul_le_mul_of_nonneg_right h₃ ht,
      mul_le_mul_of_nonneg_right hε (add_nonneg (add_nonneg hB hm) ht)]
  exact ⟨he,(le_div_iff₀ (pow_pos hη 2)).mpr (by linarith only [he,hB,ht])⟩

end RemovableSingularityLean.Weights
