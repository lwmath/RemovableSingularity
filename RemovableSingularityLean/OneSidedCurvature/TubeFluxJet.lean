/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeField
public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First-order expansion of the height flux at parallel normals

§4. The surface normal can be reversed independently of the
reference normal. At coincidence Euler's identity kills the numerator,
so the derivative of the scalar prefactor makes no contribution. The
radial slot of the fibre Hessian vanishes by homogeneity.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-- Reversing the surface normal preserves the flux. -/
theorem tube_flux_neg {G : E3 → ℝ}
    (hh : ∀ (z : E3) (t : ℝ), G (t • z) = |t| * G z)
    (r : ℝ) (N n : E3) : tubeFlux G r N (-n) = tubeFlux G r N n := by
  have he (z : E3) : G (-z) = G z := by simpa using hh z (-1)
  have hd : fderiv ℝ G (-n) = -fderiv ℝ G n := by
    have h := fderiv_comp_smul (f := G) (x := n) (-1 : ℝ)
    simp only [neg_one_smul,he] at h
    rw [h,neg_neg]
  have hg : gradient G (-n) = -gradient G n := by
    rw [gradient,gradient,hd,map_neg]
  rw [tubeFlux,tubeFlux,he,inner_neg_right,hg,neg_smul,smul_neg,neg_neg]

/-- At coincidence the derivative in the reference normal is the
fibre Hessian, scaled by the length of the ambient height gradient. -/
theorem tube_flux_jet {F : E3 → E3 → ℝ} {x n : E3}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hp : 0 < F x n) (r : ℝ) :
    tubeFlux (F x) r n n = 0 ∧ ∀ v : E3,
      fderiv ℝ (fun N => tubeFlux (F x) r N n) n v =
        r • (toDual ℝ E3).symm (joP F (x,n) v) := by
  have hc : ContDiffAt ℝ 2 (F x) n :=
    (hg.comp (f := fun z => (x,z)) n (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)
  have hd := hc.differentiableAt (by decide)
  have he : ⟪gradient (F x) n,n⟫ = F x n := by
    rw [inner_gradient_left]
    have h := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
    rw [one_smul] at h
    apply h
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [hh,abs_of_pos ht,smul_eq_mul]
  let T := fun N => F x n • gradient (F x) N - ⟪gradient (F x) N,n⟫ • gradient (F x) n
  have hz : T n = 0 := by unfold T; rw [he,sub_self]
  constructor
  · exact (congrArg ((r / F x n) • ·) hz).trans (smul_zero _)
  intro v
  have ha := (jo_grad_contdiff hc).differentiableAt one_ne_zero
  have hb : DifferentiableAt ℝ (fun N => ⟪gradient (F x) N,n⟫) n :=
    ha.inner ℝ (differentiableAt_const n)
  have hfirst : DifferentiableAt ℝ (fun N => F x n • gradient (F x) N) n :=
    ha.const_smul (F x n)
  have hT : DifferentiableAt ℝ T n :=
    hfirst.sub (hb.smul_const (gradient (F x) n))
  have hr : DifferentiableAt ℝ (fun N => r / F x N) n := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const r).mul (hd.inv hp.ne')
  have hv : fderiv ℝ (gradient (F x)) n v = (toDual ℝ E3).symm (joP F (x,n) v) := by
    apply ext_inner_right ℝ
    intro w
    rw [jo_grad_inner hc,toDual_symm_apply]
    rfl
  have hTv : fderiv ℝ T n v = F x n • (toDual ℝ E3).symm (joP F (x,n) v) := by
    unfold T
    rw [fderiv_fun_sub hfirst (hb.smul_const (gradient (F x) n)),
      fderiv_fun_const_smul ha,
      fderiv_smul_const hb,sub_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,fderiv_inner_apply ℝ ha (differentiableAt_const n),
      fderiv_const_apply,zero_apply,inner_zero_right,zero_add,hv,
      toDual_symm_apply,(joP_radial hg hh v).2,zero_smul,sub_zero]
  change fderiv ℝ (fun N => (r / F x N) • T N) n v = _
  rw [fderiv_fun_smul hr hT,add_apply,ContinuousLinearMap.smulRight_apply,
    hz,smul_zero,add_zero,smul_apply,hTv,smul_smul,div_mul_cancel₀ _ hp.ne']

end RemovableSingularityLean.OneSidedCurvature
