/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFrameIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The trace remainder in the frame identity

§5. Bound each component of the remainder using the
normal trace and the same two ellipticity constants. The denominator
is bounded away from zero independently of the direction.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

theorem flux_frame_error {P A : Mat} {l L H : ℝ} (hl : 0 < l)
    (hp : P.IsSymm) (ha : A.IsSymm) (he : frameElliptic l L P)
    (ht : (P * A).trace = -H) (hH : |H| ≤ L) :
    let ρ := Real.sqrt P.det
    ∀ i, |(fluxMZero P * A) i 0 - (fluxJP P * A) i 1 / ρ| ≤ L ^ 2 / l ^ 2 := by
  intro ρ i
  have hd : l ≤ P 1 1 ∧ P 1 1 ≤ L := by simpa [frameQuadratic] using he 0 1
  have hb : |P 0 1| ≤ L := by
    have hu := he 1 1
    have hv := he 1 (-1)
    rw [frameQuadratic,hp.apply 0 1] at hu hv
    exact abs_le.mpr ⟨by linarith only [hu,hv,hl],by linarith only [hu,hv,hl]⟩
  have hL := (abs_nonneg H).trans hH
  have hj : |fluxJP P i 1| ≤ L := by
    fin_cases i
    · simpa [fluxJP,abs_of_pos (hl.trans_le hd.1)] using hd.2
    · exact hb
  have hd' := (higher_det_bounds hl hp he).1
  have hr : l ≤ ρ := (Real.le_sqrt hl.le ((sq_nonneg _).trans hd')).mpr hd'
  rw [flux_frame_identity hp ha ((sq_pos_of_pos hl).trans_le hd') (hl.trans_le hd.1),
    sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_mul,ht,abs_neg]
  refine div_le_div₀ (sq_nonneg _) ?_ (sq_pos_of_pos hl) ?_
  · rw [sq]
    exact mul_le_mul hH hj (abs_nonneg _) hL
  · rw [sq]
    exact (mul_le_mul hr hd.1 hl.le (hl.le.trans hr)).trans (le_abs_self _)

end RemovableSingularityLean.IntrinsicFlux
