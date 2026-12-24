/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ellipticity of the graph equation for arbitrary bounded slopes

§2. Projection of a horizontal vector onto the tangent plane
loses at most a factor of the area density. The vertical Hessian has
degree minus one, so the final loss is at most the cube of that density.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter
open scoped RealInnerProductSpace

private theorem projected_norm_sq {e : E3} (he : ‖e‖ = 1) (w : E3) :
    ‖w - ⟪e, w⟫ • e‖ ^ 2 = ‖w‖ ^ 2 - ⟪e, w⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm w e]
  ring

private theorem projected_norm_lower {n e w : E3}
    (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (hw : ⟪n, w⟫ = 0) :
    ⟪n, e⟫ ^ 2 * ‖w‖ ^ 2 ≤ ‖w - ⟪e, w⟫ • e‖ ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (e - ⟪n, e⟫ • n) w) 2
  rw [sq_abs, inner_sub_left, real_inner_smul_left, hw, mul_zero, sub_zero, mul_pow,
    projected_norm_sq hn, he, one_pow] at h
  rw [projected_norm_sq he]
  linarith only [h]

private theorem slope_ray_derivative {G : E3 → ℝ}
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    {r : ℝ} (hr : 0 < r) (z : E3) : fderiv ℝ G (r • z) = fderiv ℝ G z := by
  have he : (fun y => G (r • y)) = r • G := by
    funext y
    rw [hh, abs_of_pos hr]
    rfl
  apply (smul_right_inj hr.ne').mp
  rw [← fderiv_comp_smul, he, fderiv_const_smul_field, Pi.smul_apply]

private theorem slope_hessian_radial {G : E3 → ℝ} {e : E3}
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    (hc : ContDiffAt ℝ 2 G e) : fderiv ℝ (fderiv ℝ G) e e = 0 := by
  have hd := (hc.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  rw [zero_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact (slope_ray_derivative hh hr e).trans (one_smul ℝ _).symm

/-- At every area vector with axial component one and norm at most R,
the ellipticity constant on horizontal vectors is at least l / R³. -/
theorem slope_graph_elliptic {G : E3 → ℝ} {l R : ℝ} {n N w : E3} (hl : 0 < l)
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z)
    (ht : ∀ z, ‖z‖ = 1 → ∀ v, ⟪z, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) z v v)
    (hn : ‖n‖ = 1) (hN : ‖N‖ ≤ R) (hd : ⟪n, N⟫ = 1) (hw : ⟪n, w⟫ = 0) :
    l / R ^ 3 * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) N w w := by
  have hN₀ : N ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hd
    exact zero_ne_one hd
  let e := NormedSpace.normalize N
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize hN₀
  have hv : ⟪e, w - ⟪e, w⟫ • e⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, sub_self]
  have hp := projected_norm_lower hn he hw
  rw [show ⟪n, e⟫ = ‖N‖⁻¹ by
    change ⟪n, ‖N‖⁻¹ • N⟫ = _
    rw [real_inner_smul_right, hd, mul_one]] at hp
  have h := (mul_le_mul_of_nonneg_left hp hl.le).trans (ht e he _ hv)
  have hc' := hc e (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))
  have hs := hc'.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) w e
  simp only [map_sub, map_smul, slope_hessian_radial hh hc', smul_zero, sub_zero, hs,
    zero_apply] at h
  have hpos := norm_pos_iff.mpr hN₀
  have hr := inv_pos.mpr hpos
  have heq : (fun y => fderiv ℝ G (‖N‖⁻¹ • y)) = fderiv ℝ G :=
    funext (slope_ray_derivative hh hr)
  have hd₂ := fderiv_comp_smul (f := fderiv ℝ G) (x := N) ‖N‖⁻¹
  rw [heq] at hd₂
  rw [hd₂, smul_apply, smul_apply, smul_eq_mul]
  calc
    _ ≤ l / ‖N‖ ^ 3 * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hl.le (pow_pos hpos 3)
        (pow_le_pow_left₀ hpos.le hN 3)) (sq_nonneg _)
    _ = ‖N‖⁻¹ * (l * (‖N‖⁻¹ ^ 2 * ‖w‖ ^ 2)) := by rw [div_eq_mul_inv, ← inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hr.le

end RemovableSingularityLean.LocalGeometry
