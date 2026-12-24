/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVFields
import RemovableSingularityLean.LocalGeometry.JOJoint
import RemovableSingularityLean.LocalGeometry.JODriftTrace
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Translation source in divergence form

§4. Differentiate Euler's identity in an arbitrary
horizontal direction, extending the normal-direction calculation of
SVRadial. The omitted normal entry of the ambient trace is the
horizontal Hessian applied to the translation and the normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
local notation "J" => Function.uncurry F

private theorem tube_aff_euler (hg : ContDiffAt ℝ 3 J (x,n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) :
    D J (x,n) (0,n) = F x n := by
  have hd := (hg.differentiableAt (by decide)).hasFDerivAt.comp n
    ((hasFDerivAt_const (𝕜 := ℝ) x n).prodMk (hasFDerivAt_id n))
  have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
  rw [one_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  change F x (t • n) = t * F x n
  rw [hh, abs_of_pos ht]

theorem tube_aff_euler_dx (hg : ContDiffAt ℝ 3 J (x,n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) (a : E3) :
    D (D J) (x,n) (a,0) (0,n) = D J (x,n) (a,0) := by
  have h : ContinuousAt (fun y : E3 => (y,n)) x :=
    continuousAt_id.prodMk continuousAt_const
  have he : (fun y => D J (y,n) (0,n)) =ᶠ[𝓝 x] fun y => F y n := by
    filter_upwards [h.eventually (hg.eventually (by simp)), hh] with y hy hh'
    exact tube_aff_euler hy hh'
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const n x)
  have hl := (((hg.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x hd).clm_apply (hasFDerivAt_const ((0 : E3),n) x)
  have hr := (hg.differentiableAt (by decide)).hasFDerivAt.comp x hd
  simpa using DFunLike.congr_fun ((hl.fderiv.symm.trans he.fderiv_eq).trans hr.fderiv) a

theorem tube_aff_euler_dxx (hg : ContDiffAt ℝ 3 J (x,n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) (a : E3) :
    D (D (D J)) (x,n) (a,0) (n,0) (0,n) = D (D J) (x,n) (a,0) (n,0) := by
  have h : ContinuousAt (fun y : E3 => (y,n)) x :=
    continuousAt_id.prodMk continuousAt_const
  have he : (fun y => D (D J) (y,n) (n,0) (0,n)) =ᶠ[𝓝 x]
      fun y => D J (y,n) (n,0) := by
    filter_upwards [h.eventually (hg.eventually (by simp)), hh.eventually_nhds] with y hy hh'
    exact tube_aff_euler_dx hy hh' n
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const n x)
  have hc := hg.fderiv_right (m := 2) (by decide)
  have hl := ((((hc.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x hd).clm_apply (hasFDerivAt_const (n,(0 : E3)) x)).clm_apply
      (hasFDerivAt_const ((0 : E3),n) x)
  have hr := ((hc.differentiableAt (by decide)).hasFDerivAt.comp x hd).clm_apply
    (hasFDerivAt_const (n,(0 : E3)) x)
  simpa using DFunLike.congr_fun ((hl.fderiv.symm.trans he.fderiv_eq).trans hr.fderiv) a

/-- Vertical differential of the derivative in a constant spatial direction. -/
@[expose] noncomputable def tubeAffC (F : E3 → E3 → ℝ) (a : E3) (z : E3 × E3) : E3 →L[ℝ] ℝ :=
  (D (D (Function.uncurry F)) z (a,0)).comp (ContinuousLinearMap.inr ℝ E3 E3)

theorem tube_aff_smooth (hg : ContDiffAt ℝ 3 J (x,n)) (a : E3) :
    ContDiffAt ℝ 1 (tubeAffC F a) (x,n) :=
  (((hg.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)).clm_apply
    contDiffAt_const).clm_comp contDiffAt_const

private theorem tube_aff_split (hg : ContDiffAt ℝ 3 J (x,n)) (a v b : E3) :
    D (tubeAffC F a) (x,n) (v,b) v =
    D (D (D J)) (x,n) (a,0) (v,0) (0,v) + D (joP F) (x,n) (a,0) v b := by
  have he : D (tubeAffC F a) (x,n) (v,b) v =
      D (D (D J)) (x,n) (v,b) (a,0) (0,v) := by
    have h := ((tube_aff_smooth hg a).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const v (x,n))
    have hc := (hg.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)
    have k := (((hc.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const (a,(0:E3)) (x,n))).clm_apply (hasFDerivAt_const ((0:E3),v) (x,n)))
    simpa using DFunLike.congr_fun (h.unique k) (v,b)
  rw [he,joP_deriv hg,show (v,b) = (v, (0:E3)) + ((0:E3),b) by simp]
  simp only [map_add,add_apply]
  rw [(hg.fderiv_right (m := 2) (by decide)).isSymmSndFDerivAt (by norm_num)
    (v,0) (a,0), jo_third_cycle hg (a,0) (0,v) (0,b)]

theorem tube_aff_trace (hg : ContDiffAt ℝ 3 J (x,n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hn : ‖n‖ = 1) {e : Fin 2 → E3} (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (A : Fin 2 → E3) (a : E3) :
    (∑ i, D (tubeAffC F a) (x,n) (e i,A i) (e i)) =
      -joR F (x,n) e A a - D (D J) (x,n) (a,0) (n,0) := by
  simp only [tube_aff_split hg,Finset.sum_add_distrib,joR]
  rw [joH_deriv hg,jo_frame_trace hn he ht,tube_aff_euler_dxx hg hh]
  ring

end RemovableSingularityLean.OneSidedCurvature
