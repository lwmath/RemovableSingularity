/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCoeffChange
import RemovableSingularityLean.IntrinsicFlux.FluxPhasePath
import RemovableSingularityLean.IntrinsicFlux.FluxPhaseCommute

/-!
# Angular derivative of the phase variation

§5. The mixed derivative commutation is on the
angle and an affine line in symmetric matrices. Differentiability
of the original Hessian beyond first order is unnecessary.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- First variation of the periodic arctangent on matrix entries. -/
@[expose] noncomputable def fluxPhaseChange (P H : Mat) (t : ℝ) : ℝ :=
  deriv (fun u : ℝ => fluxPhase (P + u • H) t) 0

open Filter Topology

theorem flux_phase_change_deriv {P H : Mat} (hp : P.IsSymm) (ha : H.IsSymm)
    (hd : 0 < P.det) {t : ℝ} (ht : 0 < fluxRotD P t) :
    HasDerivAt (fluxPhaseChange P H)
      ((fluxRhoChange P H * fluxRotD P t - Real.sqrt P.det * fluxRotD H t) /
        fluxRotD P t ^ 2) t := by
  let Q := fun u : ℝ => P + u • H
  have h0 : Q 0 = P := by simp [Q]
  have h (i j) : HasDerivAt (fun u => Q u i j) (H i j) 0 := by
    simpa only [Q,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (H i j)).const_add (P i j))
  obtain ⟨hs,he⟩ := flux_phase_path hp ha hd ht
  have hf := flux_phase_commute hs
  have hc := (flux_coeff_change hd h0 h ht).2.2.2
  have heq : (fun u => deriv (fluxPhase (Q u)) t) =ᶠ[𝓝 0]
      (fun u => Real.sqrt (Q u).det / fluxRotD (Q u) t - 1) := he
  have he' : deriv (fun u : ℝ => deriv (fluxPhase (Q u)) t) 0 =
      (fluxRhoChange P H * fluxRotD P t - Real.sqrt P.det * fluxRotD H t) / fluxRotD P t ^ 2 :=
    heq.deriv_eq.trans (hc.sub_const 1).deriv
  rw [← he']
  exact hf

end RemovableSingularityLean.IntrinsicFlux
