/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFrameRatio
public import RemovableSingularityLean.IntrinsicFlux.FluxSpin
import RemovableSingularityLean.IntrinsicFlux.FluxRotateVariation

/-!
# Rotation derivative of the logarithmic radius correction

§5. Evaluate the ambient differential on the actual
frame velocity. The determinant is unchanged throughout the orbit.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))
local notation "μ" => surfaceMeasure E3

theorem flux_ratio_spin {F : E3 → E3 → ℝ} {x n : E3} {e : Fin 2 → E3}
    {l L : ℝ} (hl : 0 < l) (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hp : (frameHessian (F x) n e).IsSymm)
    (hell : frameElliptic l L (frameHessian (F x) n e))
    (hr : DifferentiableAt ℝ (fluxFrameRatio F) ((x,n),e)) :
    let p : Data := ((x,n),e)
    let P := fluxFrameP F p
    fderiv ℝ (fluxFrameRatio F) p (fluxSpin p) = -(P 0 1 / P 1 1) := by
  intro p P
  have heq : fluxFrameRatio F ∘ fluxOrbit p = fluxLogRatio P := by
    funext t
    let B := fluxRotate e t
    let R := frameHessian (F x) n B
    obtain ⟨hu,hv⟩ := flux_rotate_ortho he ht t
    have hdet : R.det = P.det :=
      (higherFiberDet_eq (F x) hn hu hv).symm.trans (higherFiberDet_eq _ hn he ht)
    have hD : R 1 1 = fluxRotD P t := (flux_rotate_hessian hp t).1
    have hz : fluxRotD R 0 = R 1 1 := by simp [fluxRotD,frameQuadratic]
    change fluxLogRatio R 0 = fluxLogRatio P t
    rw [fluxLogRatio,hz,hD,hdet,fluxLogRatio]
  have h0 : fluxOrbit p 0 = p := Prod.ext rfl (flux_rotate_zero p.2)
  have hc := hr.hasFDerivAt.comp_hasDerivAt_of_eq 0 (flux_spin p) h0.symm
  rw [heq] at hc
  obtain ⟨_,_,_,_,_,_,h⟩ := flux_phase_derivatives hl hp hell 0
  simpa [fluxRotB,fluxRotD,frameQuadratic,neg_div] using! hc.unique h
end RemovableSingularityLean.IntrinsicFlux
