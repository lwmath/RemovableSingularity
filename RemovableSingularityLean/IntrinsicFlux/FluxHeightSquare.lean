/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHeightProjection
import RemovableSingularityLean.IntrinsicFlux.FluxShiftProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two terms in the integrated height bound

§5. Drop the squared defect only after the
pointwise projection estimate. Keep the two energy terms
separate and allow an infinite curvature integral.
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
local notation "D" => fderiv ℝ

theorem flux_height_square {s t H : ℝ} {a I J w : ℝ≥0∞}
    (hs : 0 < s) (ht : t ∈ Icc (0:ℝ) 1) (hH : 0 ≤ H) (hi : I ≤ J)
    (h : w ≤ E (32*s)*I + E (576*s^2*t^2*H)) :
    a^2*((w / (E s)^2)^2 + (E H)^2) ≤
      (2*(E 32)^2)*(a^2*(J / E s)^2) + (2*(E 576)^2+1)*(a^2*(E H)^2) := by
  have hn := ENNReal.ofReal_ne_zero_iff.mpr hs
  have h₀ : E (576*s^2*t^2*H) ≤ E 576*(E s)^2*E H := by
    rw [← ENNReal.ofReal_pow hs.le,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 576),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)) hH)
  have he : J / E s * E s = J := ENNReal.div_mul_cancel hn ENNReal.ofReal_ne_top
  have h₁ : w / (E s)^2 ≤ E 32*(J / E s) + E 576*E H := by
    rw [ENNReal.div_le_iff (pow_ne_zero _ hn) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine (h.trans (add_le_add (mul_le_mul_right hi _) h₀)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32)]
    calc
      _ = E 32 * E s * (J / E s * E s) + E 576*(E s)^2*E H := by rw [he]
      _ = _ := by ring
  refine (mul_le_mul_right (add_le_add ((ENNReal.pow_le_pow_left h₁).trans flux_shift_square)
    le_rfl) _).trans_eq ?_
  ring

end RemovableSingularityLean.IntrinsicFlux
