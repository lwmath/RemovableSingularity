/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRotateVariation
public import RemovableSingularityLean.IntrinsicFlux.FluxLContinuous

/-!
# Angular covariance in the ambient space

§5. A fixed ambient vector projects to the same tangent
vector throughout the rotation. Both the transverse Hessian entry
and its first variation rotate by the quadratic form rule.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

theorem flux_L_rotate {F : E3 → E3 → ℝ} {x n b : E3}
    (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪n,b⟫ = 0)
    (hp : (frameHessian (F x) n (fluxOrientedFrame n b)).IsSymm)
    (hd : 0 < (frameHessian (F x) n (fluxOrientedFrame n b)).det) (t : ℝ) (w : E3) :
    let e := fluxOrientedFrame n b
    let P := frameHessian (F x) n e
    let H := fluxNormalChange F x n e
    fluxLFrame F ((x,n),fluxRotate e t) w = fluxL P H t (fun i => ⟪e i,w⟫) := by
  intro e P H
  let E := fluxRotate e t
  let Q := frameHessian (F x) n E
  let W := w - ⟪n,w⟫ • n
  let Y := fluxFrameChange F x n e 0 W
  let Z := fluxFrameChange F x n E 0 W
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hb ho
  obtain ⟨hu,hv⟩ := flux_rotate_ortho he ht t
  have hE : E = fluxOrientedFrame n (E 0) := flux_rotate_oriented hn ho t
  have lhs : fluxLFrame F ((x,n),E) w =
      (fluxDetChange Q Z * Q 1 1 - Q.det * Z 1 1) / Q 1 1 ^ 2 -
      (Real.sqrt Q.det * fluxDRho Q Z - Q 0 1 * fluxBetaSphere F (x,n) W) / Q 1 1 := by
    have h := flux_L_expansion (F := F) (x := x) hn (hu.1 0) (hv 0) 0 w
    dsimp only at h
    change fluxRotate e t = _ at hE
    rw [← hE] at h
    have hd0 (M : Mat) : fluxRotD M 0 = M 1 1 := by simp [fluxRotD,frameQuadratic]
    have hb0 (M : Mat) : fluxRotB M 0 = M 0 1 := by simp [fluxRotB]
    simp only [hd0,hb0] at h
    exact h
  obtain ⟨hdet,hr,hδ,hz⟩ := flux_rotate_variation (F := F) (x := x) hn he ht hd t W
  have hD : Q 1 1 = fluxRotD P t := (flux_rotate_hessian hp t).1
  have hB : Q 0 1 = fluxRotB P t := (flux_rotate_hessian hp t).2
  change Q.det = P.det at hdet
  change fluxDRho Q Z = fluxDRho P Y at hr
  change fluxDetChange Q Z = fluxDetChange P Y at hδ
  change Z 1 1 = fluxRotD Y t at hz
  rw [hdet,hr,hδ,hz,hD,hB] at lhs
  exact lhs.trans (flux_L_expansion hn hb ho t w).symm

end RemovableSingularityLean.IntrinsicFlux
