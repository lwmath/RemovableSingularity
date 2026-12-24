/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPhaseChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A periodic primitive for the angular covector

§5. H is the matrix variation in the chosen normal
direction w, and K the one in direction JP w. The factor 1/ρ is
included in the logarithmic term. All entries use the fixed basis.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Primitive for the value of the angular covector on one vector. -/
@[expose] noncomputable def fluxAngularPrimitive (P H K : Mat) (t : ℝ) : ℝ :=
  let ρ := Real.sqrt P.det
  ρ * fluxPhaseChange P H t - fluxRhoChange P K / ρ * fluxLogRatio P t

/-- Variation of a minus the variation of ρ composed with the matrix M₀. -/
@[expose] noncomputable def fluxAngularValue (P H K : Mat) (t : ℝ) : ℝ :=
  let ρ := Real.sqrt P.det
  fluxAChange P H t -
    (ρ * fluxRhoChange P H - fluxRotB P t / ρ * fluxRhoChange P K) / fluxRotD P t

private theorem flux_phase_cancel {D δ ρ d b h k : ℝ} (hd : 0 < d)
    (hr : 0 < ρ) (hs : ρ ^ 2 = D) :
    ρ * ((δ / (2 * ρ) * d - ρ * h) / d ^ 2) - k / ρ * (-b / d) =
      (δ * d - D * h) / d ^ 2 - (ρ * (δ / (2 * ρ)) - b / ρ * k) / d := by
  rw [← hs]
  field_simp
  ring

theorem flux_angular_primitive {P H : Mat} {l L : ℝ} (hl : 0 < l)
    (hp : P.IsSymm) (he : frameElliptic l L P) (ha : H.IsSymm) (K : Mat) (t : ℝ) :
    HasDerivAt (fluxAngularPrimitive P H K) (fluxAngularValue P H K t) t := by
  have hd := (sq_pos_of_pos hl).trans_le (higher_det_bounds hl hp he).1
  obtain ⟨hr,ht,_,_,_,_,hlog⟩ := flux_phase_derivatives hl hp he t
  have h := flux_phase_change_deriv hp ha hd (hl.trans_le ht)
  have heq := (h.const_mul (Real.sqrt P.det)).sub (hlog.const_mul
    (fluxRhoChange P K / Real.sqrt P.det))
  unfold fluxAngularValue fluxAChange
  simp only [fluxRhoChange] at heq ⊢
  rw [flux_phase_cancel (hl.trans_le ht) hr (Real.sq_sqrt hd.le)] at heq
  exact heq

theorem flux_angular_periodic (P H K : Mat) :
    Function.Periodic (fluxAngularPrimitive P H K) (2*π) := by
  intro t
  simp only [fluxAngularPrimitive,fluxPhaseChange,fluxPhase,fluxLogRatio,fluxRotD,
    fluxRotB,Real.sin_add_two_pi,Real.cos_add_two_pi]

end RemovableSingularityLean.IntrinsicFlux
