/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularStationary
public import RemovableSingularityLean.OneSidedCurvature.HigherChangeFrame
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Tactic.Ring

/-!
# Independence of the derivative of the restricted determinant

§5. Hold the ambient normal variation fixed and polarize the
determinant identity. Orthogonal conjugation preserves the value and
first variation, also when the two frames have opposite orientations.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem flux_det_polarize (P H : Mat) :
    fluxDetChange P H = (P + H).det - P.det - H.det := by
  simp only [fluxDetChange, Matrix.det_fin_two, Matrix.add_apply]
  ring

theorem flux_rho_conjugate {Q : Mat} (hQ : Q * Q.transpose = 1) (P H : Mat) :
    fluxDRho (Q * P * Q.transpose) (Q * H * Q.transpose) = fluxDRho P H := by
  change fluxRhoChange _ _ = fluxRhoChange _ _
  rw [fluxRhoChange, fluxRhoChange, flux_det_polarize, flux_det_polarize,
    ← add_mul, ← mul_add, higher_det_change hQ, higher_det_change hQ, higher_det_change hQ]

theorem flux_rho_frame {F : E3 → E3 → ℝ} {x n : E3} {e u : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hu : Orthonormal ℝ u) (hv : ∀ i, ⟪n,u i⟫ = 0) (w : E3) :
    fluxDRho (frameHessian (F x) n u) (fluxFrameChange F x n u 0 w) =
    fluxDRho (frameHessian (F x) n e) (fluxFrameChange F x n e 0 w) := by
  let Q : Mat := Matrix.of fun i j => ⟪u i,e j⟫
  obtain ⟨hQ,_,hP⟩ := higher_hessian_change hn he ht hu hv (F x)
  have hH : fluxFrameChange F x n u 0 w =
      Q * fluxFrameChange F x n e 0 w * Q.transpose := by
    ext i j
    let G := fderiv ℝ (joP F) (x,n) (0,w)
    calc
      G (u i) (u j) = G (∑ k, ⟪u i,e k⟫ • e k) (∑ k, ⟪u j,e k⟫ • e k) := by
        rw [jo_tangent_expansion hn he ht (hv i), jo_tangent_expansion hn he ht (hv j)]
      _ = _ := by
        simp only [G, Q, fluxFrameChange, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
  rw [hP,hH]
  exact flux_rho_conjugate hQ _ _

end RemovableSingularityLean.IntrinsicFlux
