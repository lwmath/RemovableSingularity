/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Tactic.Ring

/-!
# Young's inequality for the two shift errors

§5. The mixed test error contributes one copy of
the normalized square. The bound on the scaled coefficient gives
the other eight. Both error integrals may be infinite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open scoped ENNReal

private theorem flux_shift_twice (x y : ℝ≥0∞) : 2*x*y ≤ x^2 + y^2 := by
  cases x with
  | top => simp
  | coe x =>
    cases y with
    | top => simp
    | coe y => exact ENNReal.coe_le_coe.mpr (two_mul_le_add_sq x y)

theorem flux_shift_young {a D J A s M L : ℝ≥0∞} (hs : s ≠ 0) (hs' : s ≠ ⊤)
    (hA : s*A ≤ 8) :
    ((2*a*D+D^2)*(M*A) + a^2*((L*A)*J)) / s ≤
      (M+L)*(a*A)^2 + (9*M)*(D/s)^2 + L*(a*(J/s))^2 := by
  let x := a*A
  let y := D/s
  let z := a*(J/s)
  have hy : y*s = D := ENNReal.div_mul_cancel hs hs'
  have hj : J/s*s = J := ENNReal.div_mul_cancel hs hs'
  have h₁ := add_le_add (flux_shift_twice x y) (mul_le_mul_left hA (y^2))
  have h₂ : x*z ≤ x^2 + z^2 := by
    refine le_trans ?_ (flux_shift_twice x z)
    rw [mul_assoc 2 x z,two_mul]
    exact le_self_add
  calc
    _ = M*(2*x*y + (s*A)*y^2) + L*(x*z) := by
      apply Eq.symm
      rw [ENNReal.eq_div_iff hs hs']
      conv_rhs => rw [← hy,← hj]
      unfold x z
      ring
    _ ≤ M*(x^2 + y^2 + 8*y^2) + L*(x^2 + z^2) :=
      add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)
    _ = _ := by
      unfold x y z
      ring

end RemovableSingularityLean.IntrinsicFlux
