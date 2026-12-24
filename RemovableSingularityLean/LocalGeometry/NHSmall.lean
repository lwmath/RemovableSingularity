/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First derivative bound at the scale of the separation

§2. The second derivative of the target controls the shift of
its slope. The normal derivative terms are multiplied by the height.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem nh_derivative_bound {t u v a : E → ℝ} {N : E → E} {x : E} {R K H b : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hb : 0 < b)
    (hx : x ∈ ball (0 : E) R) (hz : x + t x • N x ∈ ball (0 : E) R)
    (hv : ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 v y)
    (hh : ∀ y ∈ ball 0 R, ‖D (D v) y‖ ≤ H)
    (hs : ‖D v (x + t x • N x)‖ ≤ 1) (hn : ‖N x‖ ≤ 1)
    (hN : ‖D N x‖ ≤ H) (ha : ‖D a x‖ ≤ H)
    (ht : ‖t x‖ ≤ K*b) (hw : ‖D (v-u) x‖ ≤ K*b)
    (hp : 1/2 ≤ a x - D v (x + t x • N x) (N x))
    (he : let P := D v (x + t x • N x)
          D t x = (a x - P (N x))⁻¹ •
            (D (v-u) x + (P - D v x) + t x • (P.comp (D N x) - D a x))) :
    ‖D t x‖ ≤ (2*K*(1+3*H))*b := by
  let P := D v (x + t x • N x)
  have hdiff : ‖P - D v x‖ ≤ H*(K*b) := by
    have hh' := (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := D v) (fun y hy => ((hv y hy).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero) hh hx hz
    rw [add_sub_cancel_left, norm_smul] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans ht) hH.le)
  have hinv : ‖(a x - P (N x))⁻¹‖ ≤ 2 := by
    have hr : 0 < a x - P (N x) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hp
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_le_iff_one_le_mul₀ hr]
    change 1/2 ≤ a x - P (N x) at hp
    linarith
  have hc : ‖P.comp (D N x) - D a x‖ ≤ H+H :=
    (norm_sub_le ..).trans (add_le_add ((P.opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hs).trans hN)) ha)
  dsimp only at he
  rw [he, norm_smul]
  have hlast : ‖t x • (P.comp (D N x) - D a x)‖ ≤ K*b*(H+H) := by
    rw [norm_smul]
    exact mul_le_mul ht hc (norm_nonneg _) (by positivity)
  refine (mul_le_mul hinv ((norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add hw hdiff)) hlast)) (norm_nonneg _) (by norm_num)).trans ?_
  exact le_of_eq (by ring)

end RemovableSingularityLean.LocalGeometry
