/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRotateFrame
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameIdentity
public import RemovableSingularityLean.IntrinsicFlux.FluxPhaseDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Primitives of both angular errors

§5. Work in a fixed basis for the
endomorphism, while rotating the two directions entering its scalar
coefficients. The primitives involve only the original Hessian and
positive square roots.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Bounded circle primitive of the reciprocal transverse coefficient. -/
@[expose] noncomputable def fluxPhase (P : Mat) (t : ℝ) : ℝ :=
  Real.arctan (-fluxRotB P t / (fluxRotD P t + Real.sqrt P.det))

/-- The angular correction to the logarithm of the radius. -/
@[expose] noncomputable def fluxLogRatio (P : Mat) (t : ℝ) : ℝ :=
  Real.log (Real.sqrt (fluxRotD P t) / Real.sqrt (Real.sqrt P.det))

theorem flux_phase_derivatives {P : Mat} {l L : ℝ}
    (hl : 0 < l) (hp : P.IsSymm) (he : frameElliptic l L P) (t : ℝ) :
    let ρ := Real.sqrt P.det
    let d := fluxRotD P t
    let b := fluxRotB P t
    0 < ρ ∧ l ≤ d ∧ d ≤ L ∧ l ≤ P.det / d ∧ P.det / d ≤ L ∧
    HasDerivAt (fluxPhase P) (ρ / d - 1) t ∧
    HasDerivAt (fluxLogRatio P) (-b / d) t := by
  intro ρ d b
  have hd : l ≤ d ∧ d ≤ L := by
    simpa only [d,fluxRotD,neg_sq,Real.sin_sq_add_cos_sq,mul_one] using he (-Real.sin t) (Real.cos t)
  have hr := (sq_pos_of_pos hl).trans_le (higher_det_bounds hl hp he).1
  obtain ⟨hd',hb',hdet⟩ := flux_rotate_frame hp t
  have hd0 := hl.trans_le hd.1
  have hE : P.trace - d = frameQuadratic P (Real.cos t) (Real.sin t) := by
    unfold d fluxRotD frameQuadratic
    rw [Matrix.trace_fin_two]
    linear_combination -(P 0 0 + P 1 1) * Real.sin_sq_add_cos_sq t
  have htr : l ≤ P.trace - d ∧ P.trace - d ≤ L := by
    have hu := he (Real.cos t) (Real.sin t)
    rw [add_comm (_ ^ 2),Real.sin_sq_add_cos_sq,mul_one,mul_one] at hu
    rw [hE]
    exact hu
  have hlow := (he (d * Real.cos t + b * Real.sin t)
    (d * Real.sin t - b * Real.cos t)).1
  refine ⟨Real.sqrt_pos.mpr hr,hd.1,hd.2,?_,?_,
    flux_phase_deriv hd0 (Real.sqrt_pos.mpr hr) hd' hb'
      (hdet.trans (Real.sq_sqrt hr.le).symm)⟩
  · rw [le_div_iff₀ hd0,← hdet]
    have hn : (d * Real.cos t + b * Real.sin t) ^ 2 + (d * Real.sin t - b * Real.cos t) ^ 2 =
        d ^ 2 + b ^ 2 := by
      linear_combination (d ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t
    rw [hn] at hlow
    have hv : frameQuadratic P (d * Real.cos t + b * Real.sin t)
        (d * Real.sin t - b * Real.cos t) =
        d ^ 2 * (P.trace - d) - 2*d*b*b + b ^ 2 * d := by
      have hB : b = (P 1 1 - P 0 0) * Real.sin t * Real.cos t +
          P 0 1 * (Real.cos t ^ 2 - Real.sin t ^ 2) := rfl
      have hD : d = frameQuadratic P (-Real.sin t) (Real.cos t) := rfl
      rw [hE]
      unfold frameQuadratic at hD ⊢
      rw [hp.apply 0 1] at hD ⊢
      linear_combination 2*d*b*hB - b^2*hD
    rw [hv] at hlow
    apply le_of_mul_le_mul_left _ hd0
    linarith only [hlow,mul_nonneg hl.le (sq_nonneg b)]
  · rw [div_le_iff₀ hd0,← hdet]
    exact (sub_le_self _ (sq_nonneg b)).trans (mul_le_mul_of_nonneg_right htr.2 hd0.le)

end RemovableSingularityLean.IntrinsicFlux
