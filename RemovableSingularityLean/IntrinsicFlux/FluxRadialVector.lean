/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameIdentity
public import RemovableSingularityLean.LocalGeometry.JOBase
public import Mathlib.Analysis.InnerProductSpace.Dual
import RemovableSingularityLean.LocalGeometry.JOFrame
import RemovableSingularityLean.LocalGeometry.JORadial

/-!
# The radial vector identity

§5. Homogeneity removes the normal component
of the fiber Hessian. The radial matrix identity then determines the
two remaining components in the oriented tangent frame.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open InnerProductSpace LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace ContDiff

/-- The Riesz representative of the fiber Hessian with first argument `w`. -/
@[expose] noncomputable def fluxTensor (F : E3 → E3 → ℝ) (x n w : E3) : E3 :=
  (toDual ℝ E3).symm (joP F (x,n) w)

theorem flux_radial_vector {F : E3 → E3 → ℝ} {x n e : E3}
    (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (ho : ⟪n,e⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ z (t : ℝ), F x (t • z) = |t| * F x z)
    (hv : 0 < frameHessian (F x) n (fluxOrientedFrame n e) 1 1) :
    let v := tubeCross n e
    let P := frameHessian (F x) n (fluxOrientedFrame n e)
    fluxTensor F x n (e - (P 0 1 / P 1 1) • v) = (P.det / P 1 1) • e := by
  intro v P
  let E := fluxOrientedFrame n e
  let w := e - (P 0 1 / P 1 1) • v
  have hp : P.IsSymm := by
    ext i j
    exact joP_symmetric hg (E j) (E i)
  have ht : ⟪n,fluxTensor F x n w⟫ = 0 := by
    rw [real_inner_comm, fluxTensor, toDual_symm_apply]
    exact (joP_radial hg hh w).2
  have hc (i : Fin 2) :
      ⟪fluxTensor F x n w,E i⟫ = if i = 0 then P.det / P 1 1 else 0 := by
    unfold w
    rw [fluxTensor, toDual_symm_apply, joP_symmetric hg, map_sub, map_smul, smul_eq_mul]
    exact flux_frame_radial hp hv i
  have hE : Orthonormal ℝ E ∧ ∀ i, ⟪n,E i⟫ = 0 := flux_oriented_frame hn he ho
  have h := jo_tangent_expansion hn hE.1 hE.2 ht
  rw [Fin.sum_univ_two, hc, hc, ite_eq_left rfl, ite_eq_right one_ne_zero,
    zero_smul, add_zero] at h
  exact h.symm

end RemovableSingularityLean.IntrinsicFlux
