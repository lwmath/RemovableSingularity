/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.Wulff

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.NormNum

/-!
# Convexity of the shifted integrand

At a fixed Euclidean position, the lower bounds in H1 and H3 give an explicit
convexity margin for the supporting-plane argument in §3. The Hessian
is used only away from zero. On every line through zero, the shifted integrand
is a nonnegative multiple of the distance to the parameter at which the line
meets zero.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set AffineMap Matrix WithLp Filter Topology
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F G : E → ℝ} {e x v : E}

private theorem differentiable_fderiv_of_contDiffAt_two (h : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (fderiv ℝ F) x :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- Differentiating one-homogeneity gives a derivative constant on each positive ray. -/
private theorem fderiv_smul_of_homogeneous
    (hh : ∀ (z : E) (t : ℝ), F (t • z) = |t| * F z)
    {r : ℝ} (hr : 0 < r) (z : E) : fderiv ℝ F (r • z) = fderiv ℝ F z := by
  have h : (fun y => F (r • y)) = r • F := by
    funext y
    rw [hh, abs_of_pos hr]
    rfl
  apply (smul_right_inj hr.ne').mp
  rw [← fderiv_comp_smul, h, fderiv_const_smul_field, Pi.smul_apply]

private theorem hessian_radial_zero
    (hh : ∀ (z : E) (t : ℝ), F (t • z) = |t| * F z)
    (hc : ContDiffAt ℝ 2 F x) : fderiv ℝ (fderiv ℝ F) x x = 0 := by
  have hd := (differentiable_fderiv_of_contDiffAt_two hc).hasFDerivAt
  have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  rw [zero_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact (fderiv_smul_of_homogeneous hh hr x).trans (one_smul ℝ _).symm

/-- At a unit normal the radial component of the test direction drops out
of both Hessian slots. -/
private theorem unit_hessian_nonneg
    (hh : ∀ (z : E) (t : ℝ), F (t • z) = |t| * F z)
    (hc : ContDiffAt ℝ 2 F e) (he : ‖e‖ = 1)
    (ht : ∀ w : E, ⟪e, w⟫ = 0 → 0 ≤ fderiv ℝ (fderiv ℝ F) e w w) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ F) e v v := by
  have hrad := hessian_radial_zero hh hc
  have hsymm := hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) v e
  have hw : ⟪e, v - ⟪e, v⟫ • e⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, sub_self]
  simpa only [map_sub, map_smul, hrad, smul_zero, sub_zero, hsymm, zero_apply] using ht _ hw

private theorem unit_normalization (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem hessian_nonneg_off_zero
    (hh : ∀ (z : E) (t : ℝ), F (t • z) = |t| * F z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 F z)
    (ht : ∀ z, ‖z‖ = 1 → ∀ w : E, ⟪z, w⟫ = 0 → 0 ≤ fderiv ℝ (fderiv ℝ F) z w w)
    (hx : x ≠ 0) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ F) x v v := by
  have hr := inv_pos.mpr (norm_pos_iff.mpr hx)
  have he := unit_normalization hx
  have hu := unit_hessian_nonneg hh (hc _ (smul_ne_zero hr.ne' hx)) he (ht _ he) v
  have hs : (fun y => fderiv ℝ F (‖x‖⁻¹ • y)) = fderiv ℝ F :=
    funext (fderiv_smul_of_homogeneous hh hr)
  have hd := fderiv_comp_smul (f := fderiv ℝ F) (x := x) ‖x‖⁻¹
  rw [hs] at hd
  rw [hd, smul_apply, smul_apply, smul_eq_mul]
  exact mul_nonneg hr.le hu

private theorem norm_mul_fderiv (x v : E) :
    ‖x‖ * fderiv ℝ norm x v = ⟪x, v⟫ := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_mul, inner_zero_left]
  have hd := ((contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero).hasFDerivAt
  have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [sq] at hs
  have h := DFunLike.congr_fun ((hd.fun_mul hd).unique hs) v
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, two_smul] at h
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  simpa only [two_mul] using h

/-- Differentiate ‖x‖ D‖·‖(x)[v] = ⟪x, v⟫ at a unit vector perpendicular to v. -/
private theorem norm_hessian_tangent (he : ‖e‖ = 1) (hv : ⟪e, v⟫ = 0) :
    fderiv ℝ (fderiv ℝ norm) e v v = ‖v‖ ^ 2 := by
  have he₀ := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hc := contDiffAt_norm ℝ (n := 2) he₀
  have hd : HasDerivAt (fun t : ℝ => ‖e + t • v‖) (fderiv ℝ norm e v) 0 :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt v
  have hd₂ : HasDerivAt (fun t : ℝ => fderiv ℝ norm (e + t • v))
      (fderiv ℝ (fderiv ℝ norm) e v) 0 :=
    (differentiable_fderiv_of_contDiffAt_two hc).hasFDerivAt.hasLineDerivAt v
  have h := hd.fun_mul (hd₂.clm_apply (hasDerivAt_const _ v))
  simp only [norm_mul_fderiv] at h
  have hline : HasDerivAt (fun t : ℝ => e + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add e
  have h₀ := norm_mul_fderiv e v
  rw [he, one_mul, hv] at h₀
  simpa only [zero_smul, add_zero, h₀, zero_mul, map_zero, he, one_mul, zero_add,
    inner_zero_right, real_inner_self_eq_norm_sq] using
    h.unique (hline.inner ℝ (hasDerivAt_const _ v))

/-- On the tangent space at a unit normal the shift subtracts m times the metric. -/
private theorem shifted_hessian_tangent
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z)
    (he : ‖e‖ = 1) (hv : ⟪e, v⟫ = 0) (m : ℝ) :
    fderiv ℝ (fderiv ℝ (fun z => G z - m * ‖z‖)) e v v =
      fderiv ℝ (fderiv ℝ G) e v v - m * ‖v‖ ^ 2 := by
  have he₀ := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hdG := (differentiable_fderiv_of_contDiffAt_two (hc _ he₀)).hasFDerivAt
  have hdN := (differentiable_fderiv_of_contDiffAt_two (contDiffAt_norm ℝ he₀)).hasFDerivAt
  have h : fderiv ℝ (fun z => G z - m * ‖z‖) =ᶠ[𝓝 e]
      (fun z => fderiv ℝ G z - m • fderiv ℝ norm z) := by
    filter_upwards [eventually_ne_nhds he₀] with z hz
    have hg := ((hc z hz).differentiableAt (by norm_num)).hasFDerivAt
    have hn := ((contDiffAt_norm ℝ (n := 1) hz).differentiableAt one_ne_zero).hasFDerivAt
    exact (hg.fun_sub (hn.const_mul m)).fderiv
  rw [h.fderiv_eq, (hdG.fun_sub (hdN.fun_const_smul m)).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, norm_hessian_tangent he hv]

private theorem convexOn_line_through_zero
    (hh : ∀ (z : E) (t : ℝ), F (t • z) = |t| * F z)
    (hp : ∀ z, 0 ≤ F z) {x y : E} {s : ℝ} (hs : lineMap x y s = 0) :
    ConvexOn ℝ univ (F ∘ lineMap (k := ℝ) x y) := by
  rw [lineMap_apply_module'] at hs
  have h : F ∘ lineMap (k := ℝ) x y = fun t : ℝ => F (y - x) • dist t s := by
    funext t
    have hl : lineMap x y t = (t - s) • (y - x) := by
      rw [lineMap_apply_module', sub_smul, sub_eq_add_neg (t • (y - x)),
        ← eq_neg_of_add_eq_zero_right hs]
    rw [Function.comp_apply, hl, hh, smul_eq_mul, Real.dist_eq, mul_comm]
  rw [h]
  exact (convexOn_dist s convex_univ).smul (hp _)

private theorem convexOn_line_off_zero
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 F z)
    (ht : ∀ z, z ≠ 0 → ∀ w, 0 ≤ fderiv ℝ (fderiv ℝ F) z w w)
    {x y : E} (h : ∀ t : ℝ, lineMap x y t ≠ 0) :
    ConvexOn ℝ univ (F ∘ lineMap (k := ℝ) x y) := by
  have hd (t : ℝ) : HasDerivAt (F ∘ lineMap (k := ℝ) x y)
      (fderiv ℝ F (lineMap x y t) (y - x)) t :=
    ((hc _ (h t)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      hasDerivAt_lineMap
  have hd₂ (t : ℝ) : HasDerivAt (fun s : ℝ => fderiv ℝ F (lineMap x y s) (y - x))
      (fderiv ℝ (fderiv ℝ F) (lineMap x y t) (y - x) (y - x)) t := by
    have hg := (differentiable_fderiv_of_contDiffAt_two (hc _ (h t))).hasFDerivAt
    simpa only [map_zero, add_zero, Function.comp_apply] using
      (hg.comp_hasDerivAt t hasDerivAt_lineMap).clm_apply (hasDerivAt_const _ (y - x))
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => (hd₂ t).hasDerivWithinAt)
    (fun t _ => ht _ (h t) _)

private theorem convexOn_of_unit_hessian
    (hh : ∀ (z : E) (t : ℝ), F (t • z) = |t| * F z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 F z) (hp : ∀ z, 0 ≤ F z)
    (ht : ∀ z, ‖z‖ = 1 → ∀ w : E, ⟪z, w⟫ = 0 → 0 ≤ fderiv ℝ (fderiv ℝ F) z w w) :
    ConvexOn ℝ univ F := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h : ConvexOn ℝ univ (F ∘ lineMap (k := ℝ) x y) := by
    by_cases h₀ : ∃ t : ℝ, lineMap x y t = 0
    · obtain ⟨t, hzero⟩ := h₀
      exact convexOn_line_through_zero hh hp hzero
    · exact convexOn_line_off_zero hc (fun _ hx => hessian_nonneg_off_zero hh hc ht hx)
        (not_exists.mp h₀)
  have hl := h.2 (mem_univ (0 : ℝ)) (mem_univ 1) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Function.comp_apply,
    lineMap_apply_zero, lineMap_apply_one] at hl
  rw [lineMap_apply_module, show 1 - b = a from sub_eq_iff_eq_add.mpr hab.symm] at hl
  exact hl

/-- §3 at a fixed position. With the common lower bound l in H1 and H3,
the uniform choice m = l / 2 gives positivity off zero and global convexity. -/
theorem shifted_convex_of_elliptic {l : ℝ} (hl : 0 < l)
    (hh : ∀ (z : E) (t : ℝ), G (t • z) = |t| * G z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z)
    (hb : ∀ z, ‖z‖ = 1 → l ≤ G z)
    (ht : ∀ z, ‖z‖ = 1 → ∀ w : E, ⟪z, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) z w w) :
    (∀ z, z ≠ 0 → 0 < G z - l / 2 * ‖z‖) ∧ ConvexOn ℝ univ (fun z => G z - l / 2 * ‖z‖) := by
  have hp (z : E) (hz : z ≠ 0) : 0 < G z - l / 2 * ‖z‖ := by
    have hu := hb _ (unit_normalization hz)
    have hs := hh (‖z‖⁻¹ • z) ‖z‖
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hz), abs_of_nonneg (norm_nonneg _), mul_comm] at hs
    rw [hs]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right ((half_lt_self hl).trans_le hu)
      (norm_pos_iff.mpr hz))
  refine ⟨hp, convexOn_of_unit_hessian ?_ ?_ ?_ ?_⟩
  · intro z t
    rw [hh, norm_smul, Real.norm_eq_abs, mul_sub, mul_left_comm (l / 2)]
  · intro z hz
    exact (hc _ hz).sub ((contDiffAt_norm ℝ hz).const_smul (l / 2))
  · intro z
    by_cases hz : z = 0
    · have h₀ : G 0 = 0 := by simpa only [zero_smul, abs_zero, zero_mul] using hh z 0
      rw [hz, h₀, norm_zero, mul_zero, sub_zero]
    · exact (hp z hz).le
  · intro z hz w hw
    rw [shifted_hessian_tangent hc hz hw]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (half_le_self hl.le)
      (sq_nonneg ‖w‖)).trans (ht z hz w hw))

end

/-- The two inequalities in `slab` (§3), with the convexity margin l / 2
derived from the unit-sphere bounds. The upper bound U may be taken to be l⁻¹. -/
theorem slab_of_elliptic {G : EuclideanSpace ℝ (Fin 3) → ℝ} {l U : ℝ} (hl : 0 < l)
    (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z)
    (hb : ∀ z, ‖z‖ = 1 → l ≤ G z ∧ G z ≤ U)
    (ht : ∀ z, ‖z‖ = 1 → ∀ w, ⟪z, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) z w w)
    {n e : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (he : ‖e‖ = 1) :
    let m := l / 2
    let c := min (m ^ 2 / 2) (m / U)
    c * ‖toLp 2 (ofLp n ⨯₃ ofLp e)‖ ^ 2 ≤ G n * G e - fderiv ℝ G e n * fderiv ℝ G n e ∧
      G n * G e - fderiv ℝ G e n * fderiv ℝ G n e ≤ (2 - c) * G n * G e := by
  have hconv := (shifted_convex_of_elliptic hl hh hc (fun z hz => (hb z hz).1) ht).2
  have hd (z) (hz : ‖z‖ = 1) : HasFDerivAt G (fderiv ℝ G z) z :=
    ((hc _ (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))).differentiableAt
      (by norm_num)).hasFDerivAt
  refine slab_of_shifted_convex (U := U) (half_pos hl) hconv ?_ ?_ ?_ hn he (hd n hn) (hd e he)
  · intro z
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hh z (-1)
  · intro z
    simpa only [two_smul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using hh z 2
  · intro z hz
    exact ⟨(half_le_self hl.le).trans (hb z hz).1, (hb z hz).2⟩

end RemovableSingularityLean.RemovalCriteria
