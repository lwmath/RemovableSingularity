/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.BarrierContact
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interior contact of two disk graphs

At a local maximum of their difference minus a quadratic barrier, the
gradient difference is small and the Hessian difference is strictly
negative in every nonzero direction.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem direction_hessian_nonpos {f : Plane → ℝ} {y : Plane}
    (hf : ContDiffAt ℝ 2 f y) (hmax : IsLocalMax f y) (w : Plane) :
    fderiv ℝ (fderiv ℝ f) y w w ≤ 0 := by
  have ht : ContDiffAt ℝ 2 (fun z : Plane => y + z) 0 := contDiffAt_const.add contDiffAt_id
  have hf' : ContDiffAt ℝ 2 f (y + 0) := by rwa [add_zero]
  have hm : IsLocalMax f (y + 0) := by rwa [add_zero]
  have h := RemovalCriteria.hessian_nonpos_of_localMax
    (hf'.comp 0 ht) (hm.comp_continuous ht.continuousAt) w
  have he : fderiv ℝ (fun z => f (y + z)) = fun z => fderiv ℝ f (y + z) :=
    funext fun _ => fderiv_comp_add_left y
  change fderiv ℝ (fderiv ℝ (fun z => f (y + z))) 0 w w ≤ 0 at h
  rwa [he, fderiv_comp_add_left (f := fderiv ℝ f), add_zero] at h

/-- The gradient and Hessian differences at contact with the positive quadratic barrier. -/
theorem direction_contact {u v : Plane → ℝ} {y : Plane} {m : ℝ}
    (hy : ‖y‖ ≤ 1) (hm : 0 < m) (hu : ContDiffAt ℝ 2 u y) (hv : ContDiffAt ℝ 2 v y)
    (hmax : IsLocalMax (fun z => u z - v z - m * (2 - ‖z‖ ^ 2)) y) :
    ‖gradient u y - gradient v y‖ ≤ 2 * m ∧ ∀ w : Plane,
      fderiv ℝ (fderiv ℝ u) y w w - fderiv ℝ (fderiv ℝ v) y w w ≤ -(2 * m) * ‖w‖ ^ 2 := by
  let B := fun z : Plane => m * (2 - ‖z‖ ^ 2)
  let L : Plane →L[ℝ] Plane →L[ℝ] ℝ := -(2 * m) • (innerSL ℝ (E := Plane))
  have hB (z : Plane) : HasFDerivAt B (L z) z := by
    have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub (2 : ℝ)).const_mul m
    convert h using 1
    ext w
    simp only [L, smul_apply, smul_eq_mul, neg_apply, two_smul, add_apply]
    ring
  let f := fun z => u z - v z - B z
  have he : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ u - fderiv ℝ v - L := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with z hzu hzv
    exact (((hzu.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
      (hzv.differentiableAt (by norm_num)).hasFDerivAt).fun_sub (hB z)).fderiv
  constructor
  · have hz : fderiv ℝ f y = 0 := hmax.fderiv_eq_zero
    have hd : fderiv ℝ u y - fderiv ℝ v y = L y :=
      sub_eq_zero.mp (he.eq_of_nhds.symm.trans hz)
    have hg : gradient u y - gradient v y = -(2 * m) • y := by
      apply ext_inner_right ℝ
      intro w
      rw [inner_sub_left, inner_gradient_left, inner_gradient_left, real_inner_smul_left]
      exact DFunLike.congr_fun hd w
    have hp := mul_pos two_pos hm
    rw [hg, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hy
  · intro w
    have hc : ContDiffAt ℝ 2 f y :=
      (hu.sub hv).sub (contDiffAt_const.mul (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt))
    have h := direction_hessian_nonpos hc hmax w
    have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdv := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd := (hdu.hasFDerivAt.sub hdv.hasFDerivAt).sub (L.hasFDerivAt (x := y))
    rw [he.fderiv_eq, hd.fderiv] at h
    rw [← real_inner_self_eq_norm_sq]
    exact sub_nonpos.mp h

end RemovableSingularityLean.FiniteGenus
