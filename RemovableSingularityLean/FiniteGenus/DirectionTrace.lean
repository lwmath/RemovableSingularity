/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict elliptic trace inequality for the direction disks

§3. Completing a square in dimension two controls
the elliptic trace of the Hessian at a strict contact point. The two
mixed entries of the Hessian may be treated separately.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Contract a strict upper bound on a quadratic form with the
elliptic coefficient matrix, keeping the contribution of both axes. -/
theorem direction_trace {A : Fin 2 → Fin 2 → ℝ}
    {D : Plane →L[ℝ] Plane →L[ℝ] ℝ} {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hs : ∀ j k, A j k = A k j)
    (he : ∀ z : Plane, l * ‖z‖ ^ 2 ≤ ∑ j, ∑ k, A j k * z j * z k)
    (hd : ∀ w : Plane, D w w ≤ -(2 * m) * ‖w‖ ^ 2) :
    (∑ j, ∑ k, A j k * D (e j) (e k)) ≤ -(4 * m * l) := by
  have h₀ := he (e 0)
  have h₁ := he (e 1)
  rw [(e).orthonormal.1] at h₀ h₁
  norm_num [Fin.sum_univ_two, EuclideanSpace.basisFun_apply, PiLp.single_apply] at h₀ h₁
  have hp := hl.trans_le h₀
  have hdet : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ hp
    let z : Plane := !₂[-A 0 1, A 0 0]
    refine (mul_nonneg hl.le (sq_nonneg _)).trans ((he z).trans ?_)
    simp only [Fin.sum_univ_two, hs 1 0]
    change A 0 0 * (-A 0 1) * (-A 0 1) + A 0 1 * (-A 0 1) * A 0 0 +
      (A 0 1 * A 0 0 * (-A 0 1) + A 1 1 * A 0 0 * A 0 0) ≤ _
    exact le_of_eq (by ring)
  let w := A 0 0 • e 0 + A 0 1 • e 1
  have hw : ‖w‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 := by
    norm_num [w, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      EuclideanSpace.basisFun_apply, PiLp.single_apply]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = D w w + (A 0 0 * A 1 1 - A 0 1 ^ 2) * D (e 1) (e 1) := by
      simp only [w, Fin.sum_univ_two, hs 1 0, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    _ ≤ -(2 * m) * ‖w‖ ^ 2 +
        (A 0 0 * A 1 1 - A 0 1 ^ 2) * (-(2 * m) * ‖e 1‖ ^ 2) :=
      add_le_add (hd w) (mul_le_mul_of_nonneg_left (hd _) hdet)
    _ = -(2 * m) * (A 0 0 + A 1 1) * A 0 0 := by
      rw [hw, (e).orthonormal.1]
      ring
    _ ≤ -(2 * m) * (l + l) * A 0 0 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left (add_le_add h₀ h₁) (neg_nonpos.mpr (mul_nonneg zero_le_two hm.le)))
      hp.le
    _ = _ := by ring

end RemovableSingularityLean.FiniteGenus
