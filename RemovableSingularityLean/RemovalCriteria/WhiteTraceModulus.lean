/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteBoundaryJet
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Angular variation of the vertical acceleration

§3. Work in a tangent graph at the first trace point, after
rescaling by the cylinder radius. Its gradient vanishes at the center.
The Hessian varies with exponent one half. Changes in the velocity,
the base acceleration and the gradient contribute terms linear in
the angular separation.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem trace_quadratic_change {v w : Plane} {s k : ℝ}
    {H K : Plane →L[ℝ] Plane →L[ℝ] ℝ}
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) (hvw : ‖v - w‖ ≤ 2 * s)
    (hH : ‖H‖ ≤ 54) (hK : ‖K - H‖ ≤ k) :
    |K w w - H v v| ≤ 4 * k + 432 * s := by
  have he : K w w - H v v = (K - H) w w - H (v - w) w - H v (v - w) := by
    simp only [map_sub, sub_apply]
    ring
  have h₁ := (K - H).le_of_opNorm₂_le_of_le hK hw hw
  have h₂ := H.le_of_opNorm₂_le_of_le hH hvw hw
  have h₃ := H.le_of_opNorm₂_le_of_le hH hv hvw
  rw [Real.norm_eq_abs] at h₁ h₂ h₃
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃ |>.trans ?_)
  exact le_of_eq (by ring)

/-- The two graph acceleration identities imply a uniform angular
Hölder bound on the rescaled vertical second derivative. -/
theorem white_trace_modulus {m n a b v w x : E3} {s A B C : ℝ}
    {Q : E3 →L[ℝ] Plane} {L : Plane →L[ℝ] ℝ} {H K : Plane →L[ℝ] Plane →L[ℝ] ℝ}
    (hm : ‖m‖ = 1) (hmn : 1 / 2 ≤ |⟪m, n⟫|) (hQ : ‖Q‖ ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hC : 0 ≤ C) (hx : ‖x‖ ≤ 2 * s)
    (hab : ‖a - b‖ ≤ s) (hb : ‖b + B • n‖ ≤ 2)
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) (hvw : ‖v - w‖ ≤ 2 * s)
    (hL : ‖L‖ ≤ 54 * ‖Q x‖) (hH : ‖H‖ ≤ 54)
    (hK : ‖K - H‖ ≤ C * Real.sqrt ‖Q x‖)
    (hA : ⟪m, a + A • n⟫ = H (Q v) (Q v))
    (hB : ⟪m, b + B • n⟫ = K (Q w) (Q w) + L (Q (b + B • n))) :
    |B - A| ≤ 2000 * (C + 1) * Real.sqrt s := by
  have hq (z : E3) : ‖Q z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using Q.le_of_opNorm_le hQ z
  have hqx := (hq x).trans hx
  have hvel : ‖Q v - Q w‖ ≤ 2 * s := by
    rw [← map_sub]
    exact (hq _).trans hvw
  have hh := trace_quadratic_change ((hq _).trans hv) ((hq _).trans hw) hvel hH hK
  have hl : |L (Q (b + B • n))| ≤ 216 * s := by
    have hu := L.le_of_opNorm_le_of_le hL ((hq _).trans hb)
    rw [Real.norm_eq_abs] at hu
    linarith only [hu, hqx]
  have hi : |⟪m, a - b⟫| ≤ s := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hm, one_mul]
  have he : (B - A) * ⟪m, n⟫ =
      (K (Q w) (Q w) - H (Q v) (Q v)) + L (Q (b + B • n)) + ⟪m, a - b⟫ := by
    rw [inner_add_right, real_inner_smul_right] at hA hB
    rw [inner_sub_right]
    linarith only [hA, hB]
  have ht : |B - A| * (1 / 2) ≤ 4 * (C * Real.sqrt ‖Q x‖) + 432 * s + 216 * s + s := by
    refine (mul_le_mul_of_nonneg_left hmn (abs_nonneg (B - A))).trans ?_
    rw [← abs_mul, he]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hh hl)) hi)
  have hr : Real.sqrt ‖Q x‖ ≤ 2 * Real.sqrt s := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hs]
    linarith only [hqx, hs]
  have hu := Real.le_sqrt_self_iff.mpr hs'
  linarith only [ht, hu, mul_le_mul_of_nonneg_left hr hC,
    Real.sqrt_nonneg s, mul_nonneg hC (Real.sqrt_nonneg s)]

end RemovableSingularityLean.RemovalCriteria