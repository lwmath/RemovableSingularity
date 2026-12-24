/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Zero mean of the differentiated angular expression

§5. The angular derivative has a continuous
representative, so integration of the explicit primitive gives zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

theorem flux_angular_mean {P H : Mat} {l L : ℝ} (hl : 0 < l)
    (hp : P.IsSymm) (he : frameElliptic l L P) (ha : H.IsSymm) (K : Mat) :
    (∫ t in (0 : ℝ)..2*π, fluxAngularValue P H K t) = 0 := by
  have hd : Continuous (fluxRotD P) :=
    continuous_iff_continuousAt.mpr fun t => (flux_rotate_frame hp t).1.continuousAt
  have hb : Continuous (fluxRotB P) :=
    continuous_iff_continuousAt.mpr fun t => (flux_rotate_frame hp t).2.1.continuousAt
  have hh : Continuous (fluxRotD H) :=
    continuous_iff_continuousAt.mpr fun t => (flux_rotate_frame ha t).1.continuousAt
  have hn (t) := (hl.trans_le (flux_phase_derivatives hl hp he t).2.1).ne'
  have hc : Continuous (fluxAngularValue P H K) := by
    refine Continuous.sub (Continuous.div ?_ (hd.pow 2) (fun t => pow_ne_zero 2 (hn t)))
      (Continuous.div ?_ hd hn)
    · exact (continuous_const.mul hd).sub (continuous_const.mul hh)
    · exact continuous_const.sub ((hb.div_const _).mul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => flux_angular_primitive hl hp he ha K t) (hc.intervalIntegrable _ _)]
  simpa only [zero_add,sub_eq_zero] using flux_angular_periodic P H K 0

end RemovableSingularityLean.IntrinsicFlux
