/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOJoint
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Radial annihilation for the full fiber Hessian

§2. Homogeneity removes the normal component in either
slot, including after differentiation in a position direction.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}

theorem joP_symmetric (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n)) (v w : E3) :
    joP F (x, n) v w = joP F (x, n) w v := by
  have hc : ContDiffAt ℝ 3 (F x) n :=
    hg.comp (f := fun z => (x, z)) n (contDiffAt_const.prodMk contDiffAt_id)
  exact hc.isSymmSndFDerivAt (by norm_num) _ _

theorem joP_radial (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (v : E3) :
    joP F (x, n) n v = 0 ∧ joP F (x, n) v n = 0 := by
  have hc : ContDiffAt ℝ 3 (F x) n :=
    hg.comp (f := fun z => (x, z)) n (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (hc.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hz : joP F (x, n) n = 0 := by
    have hu := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq
      (hasDerivAt_const (1 : ℝ) (1 : ℝ))
    rw [zero_smul] at hu
    apply hu
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have eq : (fun y => F x (t • y)) = t • F x := by
      funext y
      rw [hh, abs_of_pos ht]
      rfl
    rw [one_smul]
    apply (smul_right_inj (ne_of_gt ht)).mp
    rw [← fderiv_comp_smul, eq, fderiv_const_smul_field, Pi.smul_apply]
  rw [joP_symmetric hg v n, hz, zero_apply]
  exact ⟨rfl, rfl⟩

theorem joP_position_radial (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (_hn : ‖n‖ = 1) (v w : E3) :
    D (joP F) (x, n) (v, 0) n w = 0 := by
  have he : (fun y => joP F (y, n) n w) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have hu : ContinuousAt (fun y : E3 => (y, n)) x :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hu.eventually (hg.eventually (by simp)), hh] with y hy hh'
    exact (joP_radial hy hh' w).1
  have hd := (joP_diff hg).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) n x))
  have hk := (hd.clm_apply (hasFDerivAt_const n x)).clm_apply (hasFDerivAt_const w x)
  have h := hk.fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_const] at h
  simpa using congrArg (fun T : E3 →L[ℝ] ℝ => T v) h

end RemovableSingularityLean.LocalGeometry
