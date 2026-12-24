/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeCover
public import RemovableSingularityLean.Weights.BandTiltActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing physical spacings in the two counting units

§6. Divide the tilted heights by the radius at the atom
and the vertical ones by the radius at the cube center. The error is
relative to the spacing even on arbitrarily close pairs.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real

theorem band_tilt_scale {p t a τ z q : ℝ} {x c : E3} {u : Fin 3 → ℝ}
    (hc : 0 < ‖c‖) (hp : 0 < p) (hsmall : 2*exp 1*p ≤ 1/2)
    (hx : bandCube p t u x = bandCube p t u c)
    (h : |τ-z| ≤ q*|z|) :
    |a*τ/‖x‖ - a*z/‖c‖| ≤ (2*q + 4*exp 1*p) * |a*z/‖c‖| := by
  have hd := (abs_norm_sub_norm_le _ _).trans (band_cube_diameter hp hc hx)
  have he : ‖c‖ ≤ 2*‖x‖ := by
    linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_right hsmall hc.le]
  have hr : 0 < ‖x‖ := by linarith only [he,hc]
  have hk : ‖c‖ / ‖x‖ ≤ 2 := (div_le_iff₀ hr).mpr he
  let k := ‖c‖ / ‖x‖
  have hk' : |k-1| ≤ 4*exp 1*p := by
    rw [show k-1 = (‖c‖-‖x‖)/‖x‖ by unfold k;field_simp,abs_div,abs_of_pos hr,
      abs_sub_comm,div_le_iff₀ hr]
    have H := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*exp 1*p)
    exact hd.trans (by linarith only [H])
  have hdiff : |k*τ-z| ≤ (2*q + 4*exp 1*p)*|z| := by
    rw [show k*τ-z = k*(τ-z)+(k-1)*z by ring,add_mul,mul_assoc]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < k from div_pos hc hr)]
    exact add_le_add (mul_le_mul hk h (abs_nonneg _) zero_le_two)
      (mul_le_mul_of_nonneg_right hk' (abs_nonneg _))
  rw [show a*τ/‖x‖ - a*z/‖c‖ = (a/‖c‖)*(k*τ-z) by unfold k;field_simp,
    show a*z/‖c‖ = a/‖c‖*z by ring,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans_eq (by ring)

end RemovableSingularityLean.Weights
