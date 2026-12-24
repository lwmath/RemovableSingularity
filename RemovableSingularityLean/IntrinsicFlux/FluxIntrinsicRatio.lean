/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFrameRatio
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialVector
public import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate

/-!
# Independence of the local choice of unit normal

§5. The fiber Hessian is even in the
normal. Reversing the transverse frame vector preserves the two
quantities entering the logarithm.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria

/-- Logarithmic radius correction in the intrinsic radial direction. -/
@[expose] noncomputable def fluxIntrinsicRatio (F : E3 → E3 → ℝ) (S : Set E3) (x v : E3) : ℝ :=
  let n := gapBaseNormal S x x
  fluxFrameRatio F ((x,n),fluxOrientedFrame n v)

theorem flux_intrinsic_ratio_eq {F : E3 → E3 → ℝ} {S : Set E3} {g : E3 → ℝ} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hh : ∀ z (t : ℝ), F x (t • z) = |t| * F x z) (v : E3) :
    let n := gapLocalNormal g x
    fluxIntrinsicRatio F S x v = fluxFrameRatio F ((x,n),fluxOrientedFrame n v) := by
  intro n
  unfold fluxIntrinsicRatio
  rcases tube_local_shape hs hx hg with ⟨h,_⟩ | ⟨h,_⟩
  · rw [h]
  have hH : fderiv ℝ (fderiv ℝ (F x)) (-n) = fderiv ℝ (fderiv ℝ (F x)) n :=
    tube_hessian_even hh n
  have hc : tubeCross (-n) v = -tubeCross n v := by
    rw [← tubeCrossL_apply,map_neg,neg_apply,tubeCrossL_apply]
  change gapBaseNormal S x x = -n at h
  rw [h]
  simp [fluxFrameRatio,fluxLogRatio,fluxRotD,frameQuadratic,fluxFrameP,Matrix.det_fin_two,
    frameHessian,fluxOrientedFrame,hH,hc]

/-- The intrinsic action of the fiber Hessian on a vector. -/
@[expose] noncomputable def fluxIntrinsicTensor (F : E3 → E3 → ℝ) (S : Set E3) (x w : E3) : E3 :=
  fluxTensor F x (gapBaseNormal S x x) w

theorem flux_intrinsic_tensor_eq {F : E3 → E3 → ℝ} {S : Set E3} {g : E3 → ℝ} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hh : ∀ z (t : ℝ), F x (t • z) = |t| * F x z) (w : E3) :
    fluxIntrinsicTensor F S x w = fluxTensor F x (gapLocalNormal g x) w := by
  unfold fluxIntrinsicTensor
  rcases tube_local_shape hs hx hg with ⟨h,_⟩ | ⟨h,_⟩
  · rw [h]
  rw [h,fluxTensor,fluxTensor,tube_hessian_even hh]

end RemovableSingularityLean.IntrinsicFlux
