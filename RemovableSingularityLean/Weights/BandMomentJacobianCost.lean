/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlMeeting
public import RemovableSingularityLean.LocalGeometry.SVShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of the differentiated coefficient in the annular Jacobian

§7. The small parameter absorbs a projected derivative of the
field. The other costs are its square and the ordinary test energy.
The estimate only needs a size bound for the field where f is nonzero.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

private theorem band_moment_jacobian_young {α c : ℝ} (hα : 0 < α)
    (x z t : ℝ) :
    c * (x*(16*z+2*t)) ≤ α*x^2 + c^2 / (2*α) * (256*z^2+4*t^2) := by
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2*α)]
  linarith only [sq_nonneg (α*x-c*16*z),sq_nonneg (α*x-c*2*t)]

theorem band_moment_jacobian_cost {α c M s f a u G : ℝ} {n v w D Y : E3}
    (hα : 0 < α) (hc : 0 ≤ c) (hn : ‖n‖ = 1)
    (hG : 0 ≤ G) (hu : |u| ≤ ‖Y‖) (hY : f ≠ 0 → s*‖Y‖ ≤ M)
    (hd : ‖D‖ ≤ |s*f| * (16 * |f| + 2*s*G)) :
    let T := bandCurlPair n v (u • D + a • w)
    c * (a * bandCurlPair n v w - T) ≤
      α * (f^2 * (s^2 * ‖svProj n v‖^2)) +
      c^2 / (2*α) * (256*(f^2 * ‖Y‖^2) + 4*(M^2*G^2)) := by
  intro T
  have hp : bandCurlPair n (svProj n v) D = bandCurlPair n v D := by
    have hz : bandCurlPair n n D = 0 := by
      rw [band_curl_pair,show tubeCross n n = 0 by simp [tubeCross,cross_self],neg_zero,inner_zero_left]
    change bandCurlPair n (v - ⟪n,v⟫ • n) D = _
    rw [map_sub,sub_apply,map_smul,smul_apply,hz,smul_zero,sub_zero]
  have he : a * bandCurlPair n v w - T = -(u * bandCurlPair n (svProj n v) D) := by
    unfold T
    rw [hp,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [he]
  by_cases hf : f = 0
  · have hz : D = 0 := norm_le_zero_iff.mp (by simpa [hf] using hd)
    simp only [hz,map_zero,mul_zero,neg_zero]
    positivity
  have hb : |u| * ‖D‖ ≤ |s*f| * (16*(|f| * ‖Y‖)+2*(M*G)) := by
    refine (mul_le_mul hu hd (norm_nonneg _) (norm_nonneg _)).trans ?_
    have h := mul_le_mul_of_nonneg_right (hY hf) hG
    calc
      _ = |s*f| * (16*(|f| * ‖Y‖)+2*(s*‖Y‖*G)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left h (by norm_num))) (abs_nonneg _)
  have hcurl := band_curl_bound hn (svProj n v) D
  rw [one_mul] at hcurl
  refine (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) hc).trans
    ((band_moment_jacobian_young hα (c := c) (|s*f| * ‖svProj n v‖)
      (|f| * ‖Y‖) (M*G)).trans_eq ?_)
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hcurl (abs_nonneg _)).trans ?_
    rw [mul_left_comm, mul_comm |s*f|,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · simp only [mul_pow,sq_abs]
    ring

end RemovableSingularityLean.Weights
