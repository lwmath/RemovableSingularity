/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity

/-!
# Comparing the ray integral with the cell energy

§4. The quantity obtained by integration of the
Jacobi equation can have either sign. Keep only its positive part
to estimate it by the nonnegative energy on the whole cell ray.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory

open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem tube_ray_charge {a b L C : ℝ} {w : ℝ → ℝ≥0∞} {q : ℝ → ℝ} {I : Set ℝ}
    (hi : Ioc a b ⊆ I) (hC : 0 ≤ C) (hq : IntegrableOn q (Ioc a b))
    (hl : L ≤ C * ∫ u in Ioc a b, q u)
    (hw : ∀ u ∈ Ioc a b, E (q u) ≤ w u) :
    E L ≤ E C * ∫⁻ u in I, w u := by
  refine (ENNReal.ofReal_le_ofReal hl).trans ?_
  rw [ENNReal.ofReal_mul hC]
  refine mul_le_mul_right (le_trans ?_ (lintegral_mono_set hi)) _
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hq]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    (ENNReal.ofReal_toReal_le.trans ?_)
  exact setLIntegral_mono' measurableSet_Ioc hw


end RemovableSingularityLean.OneSidedCurvature
