/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPhase
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Circle means in the fixed tangent plane

§5. The basis in which the endomorphism is written
stays fixed. Both error terms have explicit periodic primitives, so
the two means follow by integration over a full turn.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The operator of §5 as the direction varies. -/
@[expose] noncomputable def fluxRotM (P : Mat) (t : ℝ) : Mat :=
  let ρ := Real.sqrt P.det
  (fluxRotD P t)⁻¹ • (ρ • (1 : Mat) - (fluxRotB P t / ρ) • fluxJP P)

private theorem flux_phase_average {P : Mat} {l L : ℝ}
    (hl : 0 < l) (hp : P.IsSymm) (he : frameElliptic l L P) (c m : ℝ) :
    let ρ := Real.sqrt P.det
    (∫ t in (0 : ℝ)..2*π, c * (ρ / fluxRotD P t) + m * (-fluxRotB P t / fluxRotD P t)) =
      2*π*c := by
  intro ρ
  let F := fun t => c * (fluxPhase P t + t) + m * fluxLogRatio P t
  let f := fun t => c * (ρ / fluxRotD P t) + m * (-fluxRotB P t / fluxRotD P t)
  have hd (t) : HasDerivAt F (f t) t := by
    obtain ⟨_,_,_,_,_,ha,hb⟩ := flux_phase_derivatives hl hp he t
    have hu := ha.add (hasDerivAt_id' t)
    rw [sub_add_cancel] at hu
    exact (hu.const_mul c).add (hb.const_mul m)
  have hc : Continuous f := by
    have hD : Continuous (fluxRotD P) :=
      continuous_iff_continuousAt.mpr fun t => (flux_rotate_frame hp t).1.continuousAt
    have hB : Continuous (fluxRotB P) :=
      continuous_iff_continuousAt.mpr fun t => (flux_rotate_frame hp t).2.1.continuousAt
    have h (t) := (hl.trans_le (flux_phase_derivatives hl hp he t).2.1).ne'
    exact (continuous_const.mul (continuous_const.div hD h)).add
      (continuous_const.mul (hB.neg.div hD h))
  change (∫ t in (0 : ℝ)..2*π, f t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp only [F,fluxPhase,fluxLogRatio,fluxRotD,fluxRotB,Real.sin_two_pi,Real.cos_two_pi,
    Real.sin_zero,Real.cos_zero]
  ring

theorem flux_frame_means {P : Mat} {l L : ℝ}
    (hl : 0 < l) (hp : P.IsSymm) (he : frameElliptic l L P) :
    fluxRotM P 0 = fluxMZero P ∧
    (∫ t in (0 : ℝ)..2*π, P.det / fluxRotD P t) = 2*π*Real.sqrt P.det ∧
    ∀ i j, (∫ t in (0 : ℝ)..2*π, fluxRotM P t i j) = 2*π*(1 : Mat) i j := by
  let ρ := Real.sqrt P.det
  have hr : ρ ^ 2 = P.det :=
    Real.sq_sqrt ((sq_nonneg l).trans (higher_det_bounds hl hp he).1)
  refine ⟨?_,?_,?_⟩
  · simp [fluxRotM,fluxMZero,fluxRotD,fluxRotB,frameQuadratic]
  · refine Eq.trans ?_ (flux_phase_average hl hp he ρ 0)
    apply intervalIntegral.integral_congr
    intro t _
    change P.det / fluxRotD P t = ρ * (ρ / fluxRotD P t) + 0 * _
    rw [zero_mul,add_zero,← mul_div_assoc,← sq,hr]
  intro i j
  refine Eq.trans ?_ (flux_phase_average hl hp he ((1 : Mat) i j) (fluxJP P i j / ρ))
  apply intervalIntegral.integral_congr
  intro t _
  simp only [fluxRotM,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,ρ,div_eq_mul_inv]
  ring

end RemovableSingularityLean.IntrinsicFlux
