/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
public import RemovableSingularityLean.RemovalCriteria.RadialBarrier
public import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate

/-!
# The intrinsic radial coefficient

§5. Reversing the chosen unit normal reverses the second
frame vector. Both the determinant and its transverse denominator
are unchanged. The coefficient therefore uses no global orientation.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

/-- The strong ellipticity coefficient in the prescribed unit direction. -/
@[expose] noncomputable def fluxRadialA (F : E3 → E3 → ℝ) (S : Set E3) (x v : E3) : ℝ :=
  let n := gapBaseNormal S x x
  let P := frameHessian (F x) n (fluxOrientedFrame n v)
  P.det / P 1 1

theorem flux_radial_a_eq {F : E3 → E3 → ℝ} {S : Set E3} {g : E3 → ℝ} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hh : ∀ z (t : ℝ), F x (t • z) = |t| * F x z) (v : E3) :
    let n := gapLocalNormal g x
    let P := frameHessian (F x) n (fluxOrientedFrame n v)
    fluxRadialA F S x v = P.det / P 1 1 := by
  intro n P
  unfold fluxRadialA
  rcases tube_local_shape hs hx hg with ⟨h,_⟩ | ⟨h,_⟩
  · rw [h]
  have hH : fderiv ℝ (fderiv ℝ (F x)) (-n) = fderiv ℝ (fderiv ℝ (F x)) n :=
    tube_hessian_even hh n
  have hc : tubeCross (-n) v = -tubeCross n v := by
    rw [← tubeCrossL_apply, map_neg, neg_apply, tubeCrossL_apply]
  change gapBaseNormal S x x = -n at h
  rw [h]
  simp [P, Matrix.det_fin_two, frameHessian, fluxOrientedFrame, hH, hc]

end RemovableSingularityLean.IntrinsicFlux
