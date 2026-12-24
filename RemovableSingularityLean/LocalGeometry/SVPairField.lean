/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tangential Hessian of a normal speed

§2. Use the reciprocal basis to lift tangent vectors
to the parameter plane and differentiate the gradient on the
patch. Projecting the result gives the covariant Hessian.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

open ContinuousLinearMap

/-- Left inverse of the immersion differential, zero on the normal. -/
@[expose] noncomputable def svLift (X : Plane → E3) (x : Plane) : E3 →L[ℝ] Plane :=
  ∑ i, (innerSL ℝ (joDual X i x)).smulRight (b i)

/-- Tangential covariant derivative of the surface gradient in direction v. -/
@[expose] noncomputable def svHess (X N : Plane → E3) (u : Plane → ℝ) (x : Plane)
    (v : E3) : E3 :=
  let w := D (svGrad X u) x (svLift X x v)
  w - ⟪N x, w⟫ • N x

/-- Covector whose surface divergence enters the Jacobi operator. -/
@[expose] noncomputable def svPairFlux (F : E3 → E3 → ℝ) (X N : Plane → E3)
    (u : Plane → ℝ) (x : Plane) : E3 →L[ℝ] ℝ :=
  joP F (X x,N x) (svGrad X u x)

theorem sv_lift_basis (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0) (i : Fin 2) :
    svLift X x (D X x (b i)) = b i := by
  have hd := (jo_dual hc hi ht).2.2
  simp only [svLift, sum_apply, smulRight_apply, innerSL_apply_apply, hd, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sv_lift_tangent {A : E3 →L[ℝ] E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x)) (hn : ‖N x‖ = 1)
    (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    {v : E3} (hv : ⟪N x, v⟫ = 0) :
    D X x (svLift X x v) = v ∧ D N x (svLift X x v) = A v := by
  obtain ⟨_, hy, hd⟩ := jo_dual hc hi ht
  have hex := jo_dual_expand hn ht hy hd v
  rw [hv, zero_smul, sub_zero] at hex
  constructor
  · simpa only [svLift, sum_apply, smulRight_apply, innerSL_apply_apply,
      map_sum, map_smul] using hex
  · simpa only [svLift, sum_apply, smulRight_apply, innerSL_apply_apply,
      map_sum, map_smul, hT] using congrArg A hex

theorem sv_grad_smooth (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0) (hu : ContDiff ℝ 2 u) :
    ContDiffAt ℝ 1 (svGrad X u) x := by
  have h (i) : ContDiffAt ℝ 1 (fun y => D u y (b i) • Y₀ i y) x :=
    ((hu.contDiffAt.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).smul
      ((jo_dual hc hi ht).1 i)
  unfold svGrad
  simp only [Fin.sum_univ_two]
  exact (h 0).add (h 1)

theorem sv_pair_flux_smooth (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (hN : ContDiffAt ℝ 1 N x) (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x)) (hu : ContDiff ℝ 2 u) :
    ContDiffAt ℝ 1 (svPairFlux F X N u) x := by
  have hz : ContDiffAt ℝ 1 Z x := (hc.of_le (by decide)).prodMk hN
  have hp : ContDiffAt ℝ 1 (joP F ∘ Z) x := (white_coefficients_smooth hg).fst.comp x hz
  exact hp.clm_apply (sv_grad_smooth hc hi ht hu)

end RemovableSingularityLean.LocalGeometry
