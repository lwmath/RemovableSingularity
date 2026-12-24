/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Homogeneity of the horizontal Hessian

§2. Two horizontal derivatives of Euler's identity
remove the normal term from the mixed trace.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}
local notation "J" => Function.uncurry F

private theorem sv_euler (hg : ContDiffAt ℝ 3 J (x,n))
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

private theorem sv_euler_dx (hg : ContDiffAt ℝ 3 J (x,n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) :
    D (D J) (x,n) (n,0) (0,n) = D J (x,n) (n,0) := by
  have h : ContinuousAt (fun y : E3 => (y,n)) x :=
    continuousAt_id.prodMk continuousAt_const
  have he : (fun y => D J (y,n) (0,n)) =ᶠ[𝓝 x] fun y => F y n := by
    filter_upwards [h.eventually (hg.eventually (by simp)), hh] with y hy hh'
    exact sv_euler hy hh'
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const n x)
  have hl := (((hg.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x hd).clm_apply (hasFDerivAt_const ((0 : E3),n) x)
  have hr := (hg.differentiableAt (by decide)).hasFDerivAt.comp x hd
  simpa using DFunLike.congr_fun ((hl.fderiv.symm.trans he.fderiv_eq).trans hr.fderiv) n

theorem sv_euler_dxx (hg : ContDiffAt ℝ 3 J (x,n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) :
    D (D (D J)) (x,n) (n,0) (n,0) (0,n) = D (D J) (x,n) (n,0) (n,0) := by
  have h : ContinuousAt (fun y : E3 => (y,n)) x :=
    continuousAt_id.prodMk continuousAt_const
  have he : (fun y => D (D J) (y,n) (n,0) (0,n)) =ᶠ[𝓝 x]
      fun y => D J (y,n) (n,0) := by
    filter_upwards [h.eventually (hg.eventually (by simp)), hh.eventually_nhds] with y hy hh'
    exact sv_euler_dx hy hh'
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const n x)
  have hc := hg.fderiv_right (m := 2) (by decide)
  have hl := ((((hc.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x hd).clm_apply (hasFDerivAt_const (n,(0 : E3)) x)).clm_apply
      (hasFDerivAt_const ((0 : E3),n) x)
  have hr := ((hc.differentiableAt (by decide)).hasFDerivAt.comp x hd).clm_apply
    (hasFDerivAt_const (n,(0 : E3)) x)
  simpa using DFunLike.congr_fun ((hl.fderiv.symm.trans he.fderiv_eq).trans hr.fderiv) n

end RemovableSingularityLean.LocalGeometry
