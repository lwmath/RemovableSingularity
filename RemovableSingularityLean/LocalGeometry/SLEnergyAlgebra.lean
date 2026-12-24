/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic planar Jacobian estimate

§2. Rescale the linear entry estimate at each point to control the
square of a derivative. The Jacobian retains a constant coefficient.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem slope_optimize {ν K B x d : ℝ} (hν : 0 < ν) (hK : 0 < K)
    (hB : 0 < B) (hx : 0 ≤ x)
    (h : ∀ t : ℝ, 0 < t → x*t + d ≤ (B + K*B + K*t)^2 / ν / ν) :
    let M := 2*K^2 / ν / ν
    let N := 2*(1+2*K)^2 / ν / ν
    x^2 + 4*M*d ≤ 4*M*N*B^2 := by
  intro M N
  have hM : 0 < M := by unfold M; positivity
  let z := x / (2*M)
  have hz : 0 ≤ z := by unfold z; positivity
  have h' : x*(B+z) + d ≤ N*B^2 + M*z^2 := by
    refine (h (B+z) (by positivity)).trans ?_
    have he : N*B^2 + M*z^2 =
        (2*((1+2*K)*B)^2 + 2*(K*z)^2) / ν / ν := by unfold M N; ring
    rw [he]
    gcongr
    linarith only [sq_nonneg ((1+2*K)*B - K*z)]
  have he : x^2 = 4*M*(x*z - M*z^2) := by unfold z; field_simp; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h' hM.le, mul_nonneg hM.le (mul_nonneg hx hB.le)]

/-- Bound every squared entry of a matrix by the squared contraction and
curl bound plus a fixed multiple of its negative determinant. -/
theorem slope_entry_det {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < C ∧
    ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} {F : Fin 2 → Fin 2 → ℝ} {B : ℝ}, 0 < B →
      (∀ i j, |A i j| ≤ K) →
      (∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A i j * w i * w j) →
      |∑ i, ∑ j, A i j * F i j| ≤ B → |F 1 0 - F 0 1| ≤ B →
      ∀ i j, |F i j|^2 + c*(F 0 0 * F 1 1 - F 1 0 * F 0 1) ≤ C*B^2 := by
  let M := 2*K^2 / ν / ν
  let N := 2*(1+2*K)^2 / ν / ν
  refine ⟨4*M, 4*M*N, by unfold M N; positivity, ?_⟩
  intro A F B hB ha hell htr hsk i j
  apply slope_optimize hν hK hB (abs_nonneg _)
  intro t ht
  have ht' : |∑ i, ∑ j, A i j * (F i j / t)| ≤ B / t := by
    simp only [← mul_div_assoc, ← Finset.sum_div, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right htr ht.le
  have hk' : |F 1 0 / t - F 0 1 / t| ≤ B / t := by
    rw [← sub_div, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right hsk ht.le
  have h := graphbound_entry_det hν hK (div_pos hB ht).le
    (F := fun i j => F i j / t) ha hell ht' hk' i j
  rw [abs_div, abs_of_pos ht] at h
  convert mul_le_mul_of_nonneg_right h (sq_nonneg t) using 1 <;> field_simp

end RemovableSingularityLean.LocalGeometry
