/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBetaSphere
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Tactic.Ring

/-!
# The angular covector in a fixed positive basis

§5. Write the two normal variations using a fixed ambient
vector projected to the tangent plane. The second variation direction
comes from the positive quarter turn of the vertical Hessian.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

private theorem flux_L_scalar (P : Mat) (H : Vec →ₗ[ℝ] Mat) (t : ℝ) (w : Vec) :
    let ρ := Real.sqrt P.det
    let d := fluxRotD P t
    let b := fluxRotB P t
    let Y := H w
    fluxL P H t w = (fluxDetChange P Y * d - P.det * fluxRotD Y t) / d ^ 2 -
      (ρ * fluxDRho P Y - b * fluxBeta P H w) / d := by
  intro ρ d b Y
  rw [flux_L_apply]
  change _ - (ρ * fluxDRho P Y - b / ρ * fluxDRho P (H ((fluxJP P).mulVec w))) / d =
    _ - (ρ * fluxDRho P Y - b * (ρ⁻¹ * fluxDRho P (H ((fluxJP P).mulVec w)))) / d
  rw [div_eq_mul_inv b, mul_assoc b]
  rfl

theorem flux_L_expansion {F : E3 → E3 → ℝ} {x n b : E3}
    (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪n,b⟫ = 0) (t : ℝ) (w : E3) :
    let e := fluxOrientedFrame n b
    let P := frameHessian (F x) n e
    let H := fluxNormalChange F x n e
    let W := w - ⟪n,w⟫ • n
    let Y := fluxFrameChange F x n e 0 W
    let d := fluxRotD P t
    fluxL P H t (fun i => ⟪e i,w⟫) =
      (fluxDetChange P Y * d - P.det * fluxRotD Y t) / d ^ 2 -
      (Real.sqrt P.det * fluxDRho P Y - fluxRotB P t * fluxBetaSphere F (x,n) W) / d := by
  intro e P H W Y d
  obtain ⟨he,ht⟩ := flux_oriented_frame hn hb ho
  have heq : ⟪e 0,w⟫ • e 0 + ⟪e 1,w⟫ • e 1 = W := by
    simpa only [Fin.sum_univ_two] using jo_dual_expand hn ht ht (orthonormal_iff_ite.mp he) w
  have hY : H (fun i => ⟪e i,w⟫) = Y :=
    congrArg (fluxFrameChange F x n e 0) heq
  have hβ : fluxBeta P H (fun i => ⟪e i,w⟫) = fluxBetaSphere F (x,n) W :=
    (flux_beta_in_frame hn hb ho _).trans (congrArg (fluxBetaSphere F (x,n)) heq)
  rw [flux_L_scalar,hY,hβ]

end RemovableSingularityLean.IntrinsicFlux
