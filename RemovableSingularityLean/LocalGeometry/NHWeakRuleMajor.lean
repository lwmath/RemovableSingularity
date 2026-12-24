/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pointwise majorant for the weak derivative of a height coefficient

§2. The terms involving weak derivatives are all multiplied by
a coefficient bounded at the central height scale. The derivative of
the remaining first-order term is retained explicitly.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ

theorem nh_weak_rule_major {C b f a d A B : ℝ} {P Q : Dual} {W G : E}
    (hC : 0 < C) (hb : 0 < b) (ha : |a| ≤ C*b) (hA : |A| ≤ C*b)
    (hP : ‖P‖ ≤ C) (hQ : ‖Q‖ ≤ C) (hW : ‖W‖ ≤ C) (hd : |d| ≤ C) :
    |f + (a * (P G + Q W - B) + A * (P W - d))| ≤
      |f| + C*b * (C * ‖G‖ + |B| + (2*C*C + C)) := by
  have he (L : Dual) (hL : ‖L‖ ≤ C) : |L W| ≤ C * C := by
    rw [← Real.norm_eq_abs]
    exact (L.le_of_opNorm_le hL W).trans (mul_le_mul_of_nonneg_left hW hC.le)
  have hg : |P G| ≤ C * ‖G‖ := by
    rw [← Real.norm_eq_abs]
    exact P.le_of_opNorm_le hP G
  have h₁ := (abs_sub (P G + Q W) B).trans
    (add_le_add (abs_add_le .. |>.trans (add_le_add hg (he Q hQ))) (le_refl _))
  have h₂ := (abs_sub (P W) d).trans (add_le_add (he P hP) hd)
  refine (abs_add_le ..).trans (add_le_add (le_refl _) ((abs_add_le ..).trans ?_))
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul ha h₁ (abs_nonneg _) (by positivity))
    (mul_le_mul hA h₂ (abs_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

end RemovableSingularityLean.LocalGeometry
