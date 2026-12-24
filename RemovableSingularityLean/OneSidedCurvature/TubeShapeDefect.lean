/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Linarith

/-!
# Error from projection and normalization of the shape operator

§2 and §6. Each tangent projection costs at most twice
the tilt parameter times the operator bound. Normalization costs
at most one further copy of that product.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry
open scoped RealInnerProductSpace

theorem tube_shape_defect {A : E3 →L[ℝ] E3} {n e w : E3} {d ε L : ℝ}
    (hn : ‖n‖ = 1) (hw : ‖w‖ ≤ 1) (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hd : d ∈ Set.Icc (1 : ℝ) (1 + ε)) (ht : ‖n - e‖ ≤ 2 * ε)
    (hA : ‖A‖ ≤ L) (hAe : A e = 0) (ho : ∀ v, ⟪e,A v⟫ = 0) :
    ‖d⁻¹ • svProj n (A (svProj n w)) - A w‖ ≤ 5 * ε * L := by
  let B := A (svProj n w)
  have hbound (v : E3) (hv : ‖v‖ ≤ 1) : ‖A v‖ ≤ L :=
    (A.le_of_opNorm_le hA v).trans (mul_le_of_le_one_right hL hv)
  have hright : ‖B - A w‖ ≤ 2 * ε * L := by
    have hc : |⟪n,w⟫| ≤ 1 := by
      simpa only [hn,one_mul] using (abs_real_inner_le_norm n w).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg n))
    have hAn := A.le_of_opNorm_le hA (n - e)
    rw [map_sub,hAe,sub_zero] at hAn
    change ‖A (w - ⟪n,w⟫ • n) - A w‖ ≤ _
    rw [map_sub,map_smul,norm_sub_rev,sub_sub_cancel,norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hAn.trans ?_)
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_right ht hL
  have hleft : ‖svProj n B - B‖ ≤ 2 * ε * L := by
    have hb : ‖B‖ ≤ L := hbound _ ((tube_proj_le hn w).trans hw)
    have H := (abs_real_inner_le_norm (n - e) B).trans
      (mul_le_mul ht hb (norm_nonneg _) (mul_nonneg zero_le_two hε))
    rw [inner_sub_left,show ⟪e,B⟫ = 0 from ho _,sub_zero] at H
    change ‖B - ⟪n,B⟫ • n - B‖ ≤ _
    rw [norm_sub_rev,sub_sub_cancel,norm_smul,hn,mul_one,Real.norm_eq_abs]
    exact H
  have hscale : ‖A w - d • A w‖ ≤ ε * L := by
    rw [norm_sub_rev,show d • A w - A w = (d - 1) • A w by rw [sub_smul,one_smul],
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hd.1)]
    exact mul_le_mul (by linarith only [hd.2]) (hbound w hw) (norm_nonneg _) hε
  have hd' : 0 < d := zero_lt_one.trans_le hd.1
  calc
    _ = ‖d⁻¹ • (svProj n B - d • A w)‖ := by rw [smul_sub,inv_smul_smul₀ hd'.ne']
    _ ≤ ‖svProj n B - d • A w‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd').le]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd.1)
    _ ≤ ‖svProj n B - B‖ + ‖B - d • A w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 5 * ε * L := by
      linarith only [hleft,hright,hscale,norm_sub_le_norm_sub_add_norm_sub B (A w) (d • A w)]

end RemovableSingularityLean.OneSidedCurvature
