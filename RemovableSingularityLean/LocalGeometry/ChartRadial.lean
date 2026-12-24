/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.NormNum

/-!
# Ellipticity in oblique fiber coordinates

§2. Rescale the normal, then discard the radial part of the
test vector. An invertible linear change of fiber coordinates preserves
linear independence even though it need not preserve orthogonality.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : V → ℝ}

private theorem chart_ray_derivative (hh : ∀ (v : V) (r : ℝ), F (r • v) = |r| * F v)
    {r : ℝ} (hr : 0 < r) (v : V) : fderiv ℝ F (r • v) = fderiv ℝ F v := by
  have he : (fun y => F (r • y)) = r • F := by
    funext y
    rw [hh, abs_of_pos hr]
    rfl
  apply (smul_right_inj hr.ne').mp
  rw [← fderiv_comp_smul, he, fderiv_const_smul_field, Pi.smul_apply]

private theorem chart_radial_kernel (hh : ∀ (v : V) (r : ℝ), F (r • v) = |r| * F v)
    {q : V} (hc : ContDiffAt ℝ 2 F q) : fderiv ℝ (fderiv ℝ F) q q = 0 := by
  have hd := (hc.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  rw [zero_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact (chart_ray_derivative hh hr q).trans (one_smul ℝ _).symm

/-- The Hessian at the transformed normal is strictly positive on the
image of each nonzero direction perpendicular to the original normal. -/
theorem chart_oblique_hessian_pos
    (hh : ∀ (v : V) (r : ℝ), F (r • v) = |r| * F v)
    (hc : ∀ q : V, q ≠ 0 → ContDiffAt ℝ 2 F q)
    (hp : ∀ q : V, ‖q‖ = 1 → ∀ u : V, ⟪q, u⟫ = 0 → u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ F) q u u)
    {B : E →L[ℝ] V} (hi : Function.Injective B) {n w : E}
    (hn : ‖n‖ = 1) (hw : ⟪n, w⟫ = 0) (hw' : w ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ F) (B n) (B w) (B w) := by
  let r := ‖B n‖⁻¹
  let q := r • B n
  have hn' : B n ≠ 0 := fun h =>
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) (hi (h.trans (map_zero B).symm))
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn')
  have hq : ‖q‖ = 1 := by
    rw [show q = r • B n from rfl, norm_smul, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn')
  let a := ⟪q, B w⟫
  have hv : B w - a • q ≠ 0 := by
    intro he
    have he' : w = (a * r) • n := hi (by rw [map_smul, mul_smul]; exact sub_eq_zero.mp he)
    rw [he', real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hw
    exact hw' (by rw [he', hw, zero_smul])
  have ho : ⟪q, B w - a • q⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq,
      one_pow, mul_one]
    exact sub_self a
  have hq' := hc q (norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero))
  have hrad := chart_radial_kernel hh hq'
  have hsym := hq'.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (B w) q
  have ht := hp q hq _ ho hv
  simp only [map_sub, map_smul, hrad, smul_zero, sub_zero, hsym, zero_apply] at ht
  have he : (fun y => fderiv ℝ F (r • y)) = fderiv ℝ F :=
    funext (chart_ray_derivative hh hr)
  have hd := fderiv_comp_smul (f := fderiv ℝ F) (x := B n) r
  rw [he] at hd
  rw [hd, smul_apply, smul_apply, smul_eq_mul]
  exact mul_pos hr ht

end RemovableSingularityLean.LocalGeometry
