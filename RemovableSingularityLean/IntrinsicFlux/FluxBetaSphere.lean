/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRhoFrame
public import RemovableSingularityLean.IntrinsicFlux.FluxQuarterHessian
public import RemovableSingularityLean.OneSidedCurvature.HigherSurface

/-!
# The covector on the normal sphere

§5. The cross product fixes the positive quarter turn
independently of the auxiliary basis used to evaluate the derivative
of the restricted determinant. The resulting ambient covector agrees
with the angular formula in every positively oriented frame.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

open InnerProductSpace

/-- Apply the vertical Hessian and take the positive quarter turn. -/
@[expose] noncomputable def fluxQuarterP (F : E3 → E3 → ℝ) (p : E3 × E3) : E3 →L[ℝ] E3 :=
  (tubeCrossL p.2).comp ((toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (joP F p).flip)

/-- Restrict the normal variation of the vertical Hessian to the chosen basis. -/
@[expose] noncomputable def fluxVertical (F : E3 → E3 → ℝ) (p : E3 × E3)
    (e : Fin 2 → E3) : E3 →ₗ[ℝ] Mat where
  toFun w := fluxFrameChange F p.1 p.2 e 0 w
  map_add' u v := by
    have h : ((0 : E3), u + v) = (0,u) + (0,v) := by simp
    ext i j
    simp only [fluxFrameChange, Matrix.of_apply, h, map_add, add_apply, Matrix.add_apply]
  map_smul' c w := by
    have h : ((0 : E3), c • w) = c • ((0 : E3), w) := by simp
    ext i j
    simp only [fluxFrameChange, Matrix.of_apply, h, map_smul, smul_apply, Matrix.smul_apply,
      RingHom.id_apply]

/-- Ambient representative of β. Only the values on the unit sphere are used. -/
@[expose] noncomputable def fluxBetaSphere (F : E3 → E3 → ℝ) (p : E3 × E3) :
    E3 →ₗ[ℝ] ℝ :=
  if hn : ‖p.2‖ = 1 then
    let e := (jo_patch_frame hn).choose
    let P := frameHessian (F p.1) p.2 e
    (Real.sqrt P.det)⁻¹ • ((fluxDRho P).comp (fluxVertical F p e)).comp
      (fluxQuarterP F p).toLinearMap
  else 0

theorem flux_beta_sphere_eq {F : E3 → E3 → ℝ} {x n : E3} {e : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) (w : E3) :
    let P := frameHessian (F x) n e
    fluxBetaSphere F (x,n) w = (Real.sqrt P.det)⁻¹ *
      fluxDRho P (fluxFrameChange F x n e 0 (fluxQuarterP F (x,n) w)) := by
  intro P
  rw [fluxBetaSphere, dite_eq_left hn]
  obtain ⟨hu,hv⟩ := (jo_patch_frame hn).choose_spec
  let Q := frameHessian (F x) n (jo_patch_frame hn).choose
  change (Real.sqrt Q.det)⁻¹ * fluxDRho Q
    (fluxFrameChange F x n _ 0 (fluxQuarterP F (x,n) w)) = _
  have hd : Q.det = P.det :=
    (higherFiberDet_eq (F x) hn hu hv).symm.trans (higherFiberDet_eq _ hn he ht)
  rw [hd]
  exact congrArg ((Real.sqrt P.det)⁻¹ * ·) (flux_rho_frame hn he ht hu hv _)

theorem flux_beta_in_frame {F : E3 → E3 → ℝ} {x n b : E3}
    (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪n,b⟫ = 0) (w : Vec) :
    let e := fluxOrientedFrame n b
    let P := frameHessian (F x) n e
    let H := fluxNormalChange F x n e
    fluxBeta P H w = fluxBetaSphere F (x,n) (w 0 • e 0 + w 1 • e 1) := by
  intro e P H
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hb ho
  rw [flux_beta_sphere_eq hn he ht]
  let z := (fluxJP P).mulVec w
  have hz : z 0 • e 0 + z 1 • e 1 = fluxQuarterP F (x,n) (w 0 • e 0 + w 1 • e 1) :=
    flux_quarter_hessian hn hb ho w
  rw [← hz]
  rfl

end RemovableSingularityLean.IntrinsicFlux
