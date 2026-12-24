/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product energy for the distance cutoff

§5. Keep the term involving the derivative of the
cutoff separate from the energy already present in the test.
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

theorem flux_cut_square {f v A g w m b s : ℝ}
    (hv : |v| ≤ 1) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (h : w ≤ |v| * g + |f| * m) (hm : m ≤ 80 / (b*s)) :
    E (w^2 + (1 + A^2) * (f*v)^2) ≤
      2 * E (g^2 + (1 + A^2) * f^2) + E (2 * (80/b)^2) * E (f^2/s^2) := by
  have hd : w ≤ g + |f| * (80 / (b*s)) :=
    h.trans (add_le_add (mul_le_of_le_one_left hg hv)
      (mul_le_mul_of_nonneg_left hm (abs_nonneg _)))
  have ht := (pow_le_pow_left₀ hw hd 2).trans (add_sq_le (a := g) (b := |f| * (80 / (b*s))))
  rw [mul_pow (|f|),sq_abs,div_pow,mul_pow b] at ht
  have hf : (f*v)^2 ≤ f^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_abs v).symm.trans_le
      (pow_le_one₀ (abs_nonneg _) hv))
  have hk := mul_le_mul_of_nonneg_left hf (show 0 ≤ 1 + A^2 by positivity)
  have he : 2 * (80/b)^2 * (f^2/s^2) = 2 * (f^2 * (80^2/(b^2*s^2))) := by
    rw [div_pow,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  have hr : w^2 + (1 + A^2) * (f*v)^2 ≤
      2 * (g^2 + (1 + A^2) * f^2) + 2 * (80/b)^2 * (f^2/s^2) := by
    rw [he]
    linarith only [ht,hk,show 0 ≤ (1 + A^2) * f^2 by positivity]
  refine (ENNReal.ofReal_le_ofReal hr).trans (ENNReal.ofReal_add_le.trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (80/b)^2)]

end RemovableSingularityLean.IntrinsicFlux
