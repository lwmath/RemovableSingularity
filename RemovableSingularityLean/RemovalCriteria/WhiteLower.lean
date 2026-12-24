/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Ring

/-!
# Lower ellipticity bound on the graphs in White's argument

§1 and §2 and §3. At a fixed position the graph area vector
`N` has component one along the reference normal `n`. The bound `‖N‖ ≤ 3`
allows us to recover a horizontal vector from its projection onto `Nᗮ`
with loss at most four. Homogeneity costs one further factor of three.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter
open scoped RealInnerProductSpace

private theorem white_horizontal_norm_le {n N w : E3} (hn : ‖n‖ = 1) (hN : ‖N‖ ≤ 3)
    (hd : ⟪n, N⟫ = 1) (hw : ⟪n, w⟫ = 0) (t : ℝ) :
    ‖w‖ ≤ 4 * ‖w - t • N‖ := by
  have ht := abs_real_inner_le_norm n (w - t • N)
  rw [inner_sub_right, hw, real_inner_smul_right, hd, mul_one, zero_sub, abs_neg,
    hn, one_mul] at ht
  calc
    ‖w‖ ≤ ‖t • N‖ + ‖w - t • N‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖w - t • N‖ * 3 + ‖w - t • N‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add_left (mul_le_mul ht hN (norm_nonneg _) (norm_nonneg _)) _
    _ = _ := by ring

private theorem white_fderiv_on_ray {G : E3 → ℝ}
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    {r : ℝ} (hr : 0 < r) (z : E3) : fderiv ℝ G (r • z) = fderiv ℝ G z := by
  have he : (fun y => G (r • y)) = r • G := by
    funext y
    rw [hh, abs_of_pos hr]
    rfl
  apply (smul_right_inj hr.ne').mp
  rw [← fderiv_comp_smul, he, fderiv_const_smul_field, Pi.smul_apply]

private theorem white_hessian_projection {G : E3 → ℝ} {e : E3}
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    (hc : ContDiffAt ℝ 2 G e) (w : E3) (a : ℝ) :
    fderiv ℝ (fderiv ℝ G) e (w - a • e) (w - a • e) = fderiv ℝ (fderiv ℝ G) e w w := by
  have hrad : fderiv ℝ (fderiv ℝ G) e e = 0 := by
    have hd := (hc.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
    have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const (1 : ℝ) (1 : ℝ))
    rw [zero_smul] at h
    apply h
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact (white_fderiv_on_ray hh hr e).trans (one_smul ℝ _).symm
  have hs := hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) w e
  simp only [map_sub, map_smul, hrad, smul_zero, sub_zero, hs, zero_apply]

/-- Quantitative lower bound for the fiber Hessian on the horizontal directions
of a graph with area vector of norm at most three. -/
theorem white_graph_elliptic {G : E3 → ℝ} {l : ℝ} {n N w : E3} (hl : 0 < l)
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z)
    (ht : ∀ z, ‖z‖ = 1 → ∀ v, ⟪z, v⟫ = 0 → l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) z v v)
    (hn : ‖n‖ = 1) (hN : ‖N‖ ≤ 3) (hd : ⟪n, N⟫ = 1) (hw : ⟪n, w⟫ = 0) :
    l / 48 * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) N w w := by
  have hN₀ : N ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hd
    exact zero_ne_one hd
  let e := NormedSpace.normalize N
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize hN₀
  let v := w - ⟪e, w⟫ • e
  have hv : ⟪e, v⟫ = 0 := by
    unfold v
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, sub_self]
  have hwv : ‖w‖ ≤ 4 * ‖v‖ := by
    have h := white_horizontal_norm_le hn hN hd hw (⟪e, w⟫ * ‖N‖⁻¹)
    rw [mul_smul] at h
    exact h
  have hu : l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) e w w := by
    rw [← white_hessian_projection hh (hc e (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)))
      w ⟪e, w⟫]
    exact ht e he v hv
  have hpos := norm_pos_iff.mpr hN₀
  have hr := inv_pos.mpr hpos
  have hs : (fun y => fderiv ℝ G (‖N‖⁻¹ • y)) = fderiv ℝ G :=
    funext (white_fderiv_on_ray hh hr)
  have hd₂ := fderiv_comp_smul (f := fderiv ℝ G) (x := N) ‖N‖⁻¹
  rw [hs] at hd₂
  rw [hd₂, smul_apply, smul_apply, smul_eq_mul]
  calc
    _ ≤ l / 48 * (4 * ‖v‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwv 2)
        (div_nonneg hl.le (by norm_num))
    _ = (3 : ℝ)⁻¹ * (l * ‖v‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul (inv_anti₀ hpos hN) hu (mul_nonneg hl.le (sq_nonneg _)) hr.le

end RemovableSingularityLean.RemovalCriteria
