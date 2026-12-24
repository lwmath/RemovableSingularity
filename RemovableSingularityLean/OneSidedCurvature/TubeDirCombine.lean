/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the two estimates on successive margins

§4. The intermediate defect integral carries coefficient
`c + 1`. Allocate half the prescribed tilt error to each estimate after
this multiplication. All substitutions are monotone on extended
nonnegative reals, including for infinite integrals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem tube_dir_combine {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {θ : ℝ}, 0 < θ →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ {A B : ℝ}, 0 < A → 0 < B →
      ∃ D : ℝ, 0 < D ∧ ∀ {r : ℝ} {I Q T M i q : ℝ≥0∞}, 0 < r →
        i ≤ E c * (Q + T) + E α * I + E (A / (r / 3) ^ 3) * M →
        Q ≤ E k * T + E β * I + E (B / (r / 3) ^ 3) * M →
        q ≤ Q → i + q ≤ E C * T + E θ * I + E (D / r ^ 3) * M := by
  refine ⟨c + (c + 1) * k,by positivity,?_⟩
  intro θ hθ
  let α := θ / 2
  let β := α / (c + 1)
  have ha : 0 < α := half_pos hθ
  have hb : 0 < β := div_pos ha (by positivity)
  have he : E θ = E α + E (c + 1) * E β := by
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add ha.le (by positivity)]
    congr 1
    unfold β
    rw [mul_div_cancel₀ _ (by positivity : c + 1 ≠ 0)]
    exact (add_halves θ).symm
  refine ⟨α,β,ha,hb,?_⟩
  intro A B hA hB
  refine ⟨27 * (A + (c + 1) * B),by positivity,?_⟩
  intro r I Q T M i q hr hi hQ hq
  have hD : 27 * (A + (c + 1) * B) / r ^ 3 =
      A / (r / 3) ^ 3 + (c + 1) * (B / (r / 3) ^ 3) := by ring
  have hsub := hi.trans (add_le_add_left
    (add_le_add_left (mul_le_mul_right (add_le_add_left hQ T) _) _) _)
  refine (add_le_add hsub (hq.trans hQ)).trans_eq ?_
  rw [hD,he]
  simp (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,ENNReal.ofReal_one]
  ring

end RemovableSingularityLean.OneSidedCurvature
