/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Young estimates for the normal change in a turn

Use the height and logarithmic gradient on the good set. Elsewhere,
charge the normal change to the curvature integral. Both estimates
use the same coefficient for the second square.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open scoped ENNReal Real
local notation "E" => ENNReal.ofReal

private theorem flux_turn_factor {a m s N M : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hM : 0 ≤ M) (hN : N ≤ 24*M) :
    a^2 / (s*(2*π*s)) * (m*N) ≤ a^2 / s^2 * (24*m*M) := by
  have hden : s^2 ≤ s*(2*π*s) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs.le
      (by linarith only [Real.one_le_pi_div_two])) hs.le
  calc
    _ ≤ a^2 / (s*(2*π*s)) * (m*(24*M)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN hm) (by positivity)
    _ ≤ a^2 / s^2 * (m*(24*M)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hs)
        hden) (by positivity)
    _ = _ := by ring

private theorem flux_turn_young {η : ℝ} (hη : 0 < η) (m x y : ℝ) :
    24*m*(x*y) ≤ η*x^2 + (24*m)^2 / (4*η)*y^2 := by
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*η*x - 24*m*y)]

theorem flux_good_young {a m η s h A t Z N : ℝ} (hm : 0 ≤ m) (hη : 0 < η) (hs : 0 < s)
    (hN : N ≤ 24*s*t*A + 4*(h*Z)) (hh : 0 ≤ h) (hA : 0 ≤ A) (ht : 0 ≤ t) (hZ : 0 ≤ Z) :
    E (a^2 / (s*(2*π*s)) * (m*N)) ≤
      E η * ((E |a| * E t / E s)^2 + (E |a| * E Z)^2) +
      E ((24*m)^2 / (4*η)) * ((E |a|)^2 * ((E h / (E s)^2)^2 + (E A)^2)) := by
  let C := (24*m)^2 / (4*η)
  have hc : 0 ≤ C := by unfold C; positivity
  have h' : a^2 / (s*(2*π*s)) * (m*N) ≤
      η * ((|a| * t/s)^2 + (|a| * Z)^2) + C * (|a| ^ 2 * ((h/s^2)^2 + A^2)) := by
    calc
      _ ≤ a^2 / s^2 * (24*m*(s*t*A + h*Z)) :=
        flux_turn_factor hm hs (by positivity) (by linarith only [hN,mul_nonneg hh hZ])
      _ = 24*m*(|a| * t/s*(|a| * A)) + 24*m*(|a| * Z*(|a| * (h/s^2))) := by
        rw [← sq_abs a]
        field_simp
      _ ≤ _ := (add_le_add (flux_turn_young hη m (|a| * t/s) (|a| * A))
        (flux_turn_young hη m (|a| * Z) (|a| * (h/s^2)))).trans_eq (by unfold C; ring)
  refine (ENNReal.ofReal_le_ofReal h').trans (ENNReal.ofReal_add_le.trans_eq ?_)
  rw [ENNReal.ofReal_mul hη.le,ENNReal.ofReal_mul hc,ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (by positivity : 0 ≤ |a| * t/s),ENNReal.ofReal_div_of_pos hs,
    ENNReal.ofReal_pow (by positivity : 0 ≤ |a| * Z),ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_pow (abs_nonneg _),
    ENNReal.ofReal_pow (by positivity : 0 ≤ h/s^2),ENNReal.ofReal_div_of_pos (sq_pos_of_pos hs),
    ENNReal.ofReal_pow hs.le,ENNReal.ofReal_pow hA]

theorem flux_bad_young {a m η s N : ℝ} {J : ℝ≥0∞}
    (hm : 0 ≤ m) (hη : 0 < η) (hs : 0 < s) (hn : 0 ≤ N) (hN : E N ≤ J) :
    E (a^2 / (s*(2*π*s)) * (m*N)) ≤
      E η * E (a^2/s^2) + E ((24*m)^2 / (4*η)) * ((E |a|)^2 * (J / E s)^2) := by
  let C := (24*m)^2 / (4*η)
  have hc : 0 ≤ C := by unfold C; positivity
  have h' : a^2 / (s*(2*π*s)) * (m*N) ≤ η * (a^2/s^2) + C * (|a| ^ 2 * (N/s)^2) := by
    calc
      _ ≤ a^2 / s^2 * (24*m*N) := flux_turn_factor hm hs hn (by linarith only [hn])
      _ = 24*m*(|a| / s*(|a| * (N/s))) := by
        rw [← sq_abs a]
        field_simp
      _ ≤ _ := (flux_turn_young hη m (|a| / s) (|a| * (N/s))).trans_eq (by
        rw [div_pow,mul_pow |a| (N/s),sq_abs])
  refine (ENNReal.ofReal_le_ofReal h').trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_mul hη.le,ENNReal.ofReal_mul hc,ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (abs_nonneg _),ENNReal.ofReal_pow (div_nonneg hn hs.le),
    ENNReal.ofReal_div_of_pos hs]
  exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right
    (ENNReal.pow_le_pow_left (ENNReal.div_le_div_right hN _)) _) _)

end RemovableSingularityLean.IntrinsicFlux
