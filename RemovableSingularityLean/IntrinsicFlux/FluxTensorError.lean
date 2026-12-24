/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialVector
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Error in the radial vector identity

§5. The two tangential errors control the vector error
after multiplication by the fiber Hessian. The transverse coefficient
also contributes the difference between the two radial weights.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open InnerProductSpace LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace ContDiff

theorem flux_tensor_error {F : E3 → E3 → ℝ} {x n e R : E3} {s m B L : ℝ}
    (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (ho : ⟪n,e⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ z (t : ℝ), F x (t • z) = |t| * F x z)
    (hv : 0 < frameHessian (F x) n (fluxOrientedFrame n e) 1 1)
    (hR : ⟪n,R⟫ = 0) (hL : ‖joP F (x,n)‖ ≤ L) :
    let v := tubeCross n e
    let P := frameHessian (F x) n (fluxOrientedFrame n e)
    let b := P 0 1 / P 1 1
    |⟪R,e⟫ - 1/s| ≤ B → |⟪R,v⟫ + m*b| ≤ B →
    ‖fluxTensor F x n R - ((P.det / P 1 1) / s) • e‖ ≤ L * (2*B + |m - 1/s| * |b|) := by
  intro v P b h₁ h₂
  let w := (1/s) • (e - b • v)
  have hr : fluxTensor F x n (e - b • v) = (P.det / P 1 1) • e :=
    flux_radial_vector hn he ho hg hh hv
  have hw : ((P.det / P 1 1) / s) • e = fluxTensor F x n w := by
    rw [show (P.det / P 1 1) / s = (1/s) * (P.det / P 1 1) by ring, mul_smul, ← hr]
    unfold fluxTensor w
    rw [map_smul, map_smul]
  rw [hw, fluxTensor, fluxTensor, ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map]
  refine ((joP F (x,n)).le_of_opNorm_le hL _).trans
    (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg (joP F (x,n))).trans hL))
  obtain ⟨hE,ht⟩ := flux_oriented_frame hn he ho
  have hv' : ‖v‖ = 1 := hE.1 1
  have hex := jo_tangent_expansion hn hE ht hR
  rw [Fin.sum_univ_two] at hex
  change ⟪R,e⟫ • e + ⟪R,v⟫ • v = R at hex
  have hd : R - w = (⟪R,e⟫ - 1/s) • e + (⟪R,v⟫ + 1/s*b) • v := by
    unfold w
    rw [smul_sub, smul_smul, sub_smul, add_smul]
    conv_lhs => rw [← hex]
    abel
  have ht' : |⟪R,v⟫ + 1/s*b| ≤ B + |m - 1/s| * |b| := by
    rw [show ⟪R,v⟫ + 1/s*b = (⟪R,v⟫ + m*b) - (m - 1/s)*b by ring]
    exact (abs_sub _ _).trans (add_le_add h₂ (abs_mul _ _).le)
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he, hv', mul_one,
    mul_one, two_mul, add_assoc]
  exact add_le_add h₁ ht'

end RemovableSingularityLean.IntrinsicFlux
