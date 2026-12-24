/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeMetric
public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
public import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
public import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The projected output of the physical line operator

§6. The field before projection need not be tangent.
Use the mixed metric comparison in the first slot and absorb the
projected square against the same square on the other side.
-/

public section

namespace RemovableSingularityLean.Weights

open LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem band_line_square {F : E3 → E3 → ℝ} {x n : E3} {B : E3 →L[ℝ] E3}
    {ε d A K : ℝ} {v z : E3} (hn : ‖n‖ = 1)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ w (t : ℝ), F x (t • w) = |t| * F x w)
    (hε : 0 ≤ ε) (hd : 0 < d) (hb : ‖B‖ ≤ K)
    (hm : ∀ u w : E3, ⟪n,u⟫ = 0 →
      |⟪B u,B w⟫ - joP F (x,n) u w| ≤ ε*‖u‖*‖w‖)
    (hv : d*‖v‖ ≤ A) (hz : d*‖B v-z‖ ≤ ε) :
    joP F (x,n) (svProj n v) (svProj n v) - ‖z‖^2 ≤
      ((3*A^2+2*K*A)*ε)*(1/d^2) := by
  let u := svProj n v
  let P := joP F (x,n)
  have he : P u u = P u v := by
    change P u (v - ⟪n,v⟫ • n) = P u v
    rw [map_sub,map_smul,show P u n = 0 from (joP_radial hg hh u).2,smul_zero,sub_zero]
  have hu : d*‖u‖ ≤ A :=
    (mul_le_mul_of_nonneg_left (tube_proj_le hn _) hd.le).trans hv
  have ht : ⟪n,u⟫ = 0 := tube_proj_tangent hn v
  have h (w : E3) (hw : d*‖w‖ ≤ A) : |⟪B u,B w⟫ - P u w| * d^2 ≤ ε*A^2 := by
    refine (mul_le_mul_of_nonneg_right (hm u w ht) (sq_nonneg _)).trans ?_
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul hu hw (by positivity) ((by positivity : 0 ≤ d*‖u‖).trans hu)) hε
    linarith only [h']
  have h₁ := (abs_le.mp (show |⟪B u,B u⟫ - P u u| ≤ ε*A^2/d^2 from
    (le_div_iff₀ (by positivity)).mpr (h u hu))).2
  rw [real_inner_self_eq_norm_sq] at h₁
  have h₂ := (abs_le.mp (show |⟪B u,B v⟫ - P u v| ≤ ε*A^2/d^2 from
    (le_div_iff₀ (by positivity)).mpr (h v hv))).1
  rw [← he] at h₂
  have hK : 0 ≤ K := (norm_nonneg _).trans hb
  have hB : d*‖B u‖ ≤ K*A := by
    refine (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hb u) hd.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu hK
  have h₃ : ⟪B u,B v-z⟫ ≤ K*A*ε/d^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_right (real_inner_le_norm _ _) (sq_nonneg _)).trans ?_
    have h' := mul_le_mul hB hz (by positivity) ((by positivity : 0 ≤ d*‖B u‖).trans hB)
    linarith only [h']
  rw [inner_sub_right] at h₃
  have h₄ := sq_nonneg ‖B u-z‖
  rw [norm_sub_sq_real] at h₄
  change P u u - ‖z‖^2 ≤ _
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,h₄]

end RemovableSingularityLean.Weights
