/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing one angular derivative with the shape difference

§4. The graph normal is constant along the
vertical axis. Subtracting a vertical vector makes a given direction
tangent to the reference graph without changing its normal derivative.
Pair the derivative of the projected surface normal with a vector in
that reference tangent plane.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

variable {S : Set E3} {x e : E3} {g w : E3 → ℝ} {M : ℝ}

/-- The differential of the extended reference normal annihilates the
vertical axis. -/
theorem tube_normal_vertical (he : ‖e‖ = 1)
    (hd : DifferentiableAt ℝ (leafNormal (graphHeight e w)) x) :
    D (leafNormal (graphHeight e w)) x e = 0 := by
  let N := leafNormal (graphHeight e w)
  have heq (r : ℝ) : N (x + r • e) = N x := by
    have hg : gradient (graphHeight e w) (x + r • e) = gradient (graphHeight e w) x := by
      rw [gradient, gradient, ← fderiv_comp_add_right,
        show (fun z => graphHeight e w (z + r • e)) = fun z => graphHeight e w z + r from
          funext (fun z => graphHeight_translate he w z r), fderiv_add_const]
    unfold N leafNormal
    rw [hg]
  have h : HasDerivAt (fun r : ℝ => N (x + r • e)) (D N x e) 0 :=
    hd.hasFDerivAt.hasLineDerivAt e
  simp only [heq] at h
  exact h.unique (hasDerivAt_const _ _)

/-- The vertical correction to a direction is measured by its scalar
product with the reference normal times the ambient gradient length. -/
theorem tube_normal_lift (he : ‖e‖ = 1)
    (hh : DifferentiableAt ℝ (graphHeight e w) x)
    (hd : DifferentiableAt ℝ (leafNormal (graphHeight e w)) x) (t : E3) :
    let h := graphHeight e w
    let N := leafNormal h
    D N x t = tubeReference e w x (t - (‖gradient h x‖ * ⟪N x,t⟫) • e) := by
  intro h N
  have ha : ⟪gradient h x,e⟫ = 1 := by
    rw [inner_gradient_left, leaf_axial_derivative (graphHeight_translate he w) hh]
  have hr : ‖gradient h x‖ * ⟪N x,e⟫ = 1 := by
    rw [← real_inner_smul_left, show ‖gradient h x‖ • N x = gradient h x from
      NormedSpace.norm_smul_normalize _, ha]
  have ht : ⟪N x,t - (‖gradient h x‖ * ⟪N x,t⟫) • e⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, mul_right_comm, hr, one_mul, sub_self]
  rw [tubeReference_tangent ht, map_sub, map_smul, tube_normal_vertical he hd,
    smul_zero, sub_zero]

private theorem tube_angular_identity {m N : E3 → E3} {T t : E3}
    (hm : DifferentiableAt ℝ m x) (hd : DifferentiableAt ℝ N x)
    (hNT : ⟪N x,T⟫ = 0) (ht : ⟪m x,t⟫ = 0) :
    let v := fun y => svProj (N y) (m y)
    let A := (D m x).comp (svProj (m x))
    ⟪D v x t,T⟫ = ⟪A t,T⟫ - ⟪N x,m x⟫ * ⟪D N x t,T⟫ := by
  intro v A
  have hv : v = fun y => m y - ⟪N y,m y⟫ • N y := rfl
  have ha : A t = D m x t := by
    change D m x (t - ⟪m x,t⟫ • m x) = _
    rw [ht, zero_smul, sub_zero]
  have hi := hd.inner ℝ hm
  have hp : DifferentiableAt ℝ (fun y => ⟪N y,m y⟫ • N y) x := hi.smul hd
  rw [ha, hv, fderiv_fun_sub hm hp, fderiv_fun_smul hi hd, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hNT, mul_zero, add_zero]

private theorem tube_angle_bound {n N t T : E3} {R : E3 →L[ℝ] E3} {f r : ℝ}
    (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (he : ‖e‖ = 1) (hT : ‖T‖ = 1)
    (ht : ⟪n,t⟫ = 0) (hclose : ‖n - N‖ ≤ 2 * f) (hr : r ∈ Icc (1 : ℝ) 2)
    (hR : ‖R‖ ≤ M) (a : ℝ) :
    |a - ⟪N,n⟫ * (⟪R t,T⟫ - (r * ⟪N,t⟫) * ⟪R e,T⟫) - (a - ⟪R t,T⟫)| ≤
      8 * M * f * ‖t‖ := by
  have hm := (norm_nonneg _).trans hR
  have hf : 0 ≤ f := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hclose) zero_lt_two
  have hb (v : E3) : |⟪R v,T⟫| ≤ M * ‖v‖ := by
    have h := abs_real_inner_le_norm (R v) T
    rw [hT,mul_one] at h
    exact h.trans (R.le_of_opNorm_le hR v)
  have he' : |⟪R e,T⟫| ≤ M := by simpa only [he,mul_one] using hb e
  have hc : |⟪N,n⟫| ≤ 1 := by
    simpa only [hn,hN,mul_one] using abs_real_inner_le_norm N n
  have hd : |1 - ⟪N,n⟫| ≤ 2 * f := by
    have h := abs_real_inner_le_norm (n - N) n
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at h
    exact h.trans hclose
  have hw : |⟪N,t⟫| ≤ 2 * f * ‖t‖ := by
    have h := abs_real_inner_le_norm (N - n) t
    rw [inner_sub_left, ht, sub_zero, norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
  have hr' : |r| ≤ 2 := (abs_of_nonneg (zero_le_one.trans hr.1)).trans_le hr.2
  calc
    _ = |(1 - ⟪N,n⟫) * ⟪R t,T⟫ + ⟪N,n⟫ * (r * ⟪N,t⟫ * ⟪R e,T⟫)| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ (2 * f) * (M * ‖t‖) + 1 * (2 * (2 * f * ‖t‖) * M) := by
      simp only [abs_mul]
      have ht' := hb t
      gcongr
    _ ≤ 8 * M * f * ‖t‖ := by
      linarith only [mul_nonneg (mul_nonneg hm hf) (norm_nonneg t)]

/-- The angular derivative in the reference tangent plane differs from
the corresponding row of the shape difference by a tilt error. The
direction t may be any tangent vector to the given surface. -/
theorem tube_angular_row (hg : defines_surface_at 2 g S x) (he : ‖e‖ = 1)
    (hc : ContDiffAt ℝ 2 (graphHeight e w) x)
    (hr : ‖gradient (graphHeight e w) x‖ ∈ Icc (1 : ℝ) 2)
    (hM : ‖D (gradient (graphHeight e w)) x‖ ≤ M)
    (hclose : ‖leafNormal g x - leafNormal (graphHeight e w) x‖ ≤ 2 * tubeTilt S e w x)
    {T t : E3} (hT : ‖T‖ = 1) (hNT : ⟪leafNormal (graphHeight e w) x,T⟫ = 0)
    (ht : ⟪leafNormal g x,t⟫ = 0) :
    let N := leafNormal (graphHeight e w)
    let m := leafNormal g
    let v := fun y => svProj (N y) (m y)
    let A := (D m x).comp (svProj (m x))
    |⟪D v x t,T⟫ - ⟪(A - tubeReference e w x) t,T⟫| ≤
      8 * M * tubeTilt S e w x * ‖t‖ := by
  intro N m v A
  obtain ⟨hm,hn,_,_⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hm' : DifferentiableAt ℝ m x := hm.differentiableAt one_ne_zero
  have hh := hc.differentiableAt (by decide)
  have hN : ‖N x‖ = 1 := (graph_height_reference_normal he hh).2.2.2.1
  obtain ⟨hd,_,hR⟩ := tube_shape_norm hc hr.1
  have hR' : ‖tubeReference e w x‖ ≤ M := hR.trans hM
  have hid : ⟪D v x t,T⟫ = ⟪A t,T⟫ - ⟪N x,m x⟫ * ⟪D N x t,T⟫ :=
    tube_angular_identity hm' hd hNT ht
  rw [hid, tube_normal_lift he hh hd t, map_sub, map_smul, inner_sub_left,
    real_inner_smul_left, sub_apply, inner_sub_left]
  exact tube_angle_bound hn hN he hT ht hclose hr hR' _

end RemovableSingularityLean.OneSidedCurvature
