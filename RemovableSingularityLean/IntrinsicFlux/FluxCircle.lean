/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Circle comparison along a smooth arc

For fixed terminal time, differentiate the comparison point for the
remaining time. Only the two errors in the frame equations contribute.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

/-- Position after travelling a distance `t` along the comparison circle. -/
@[expose] noncomputable def fluxCircle (r t : ℝ) (x e v : E3) : E3 :=
  x + r • ((Real.cos (t/r)-1) • e + Real.sin (t/r) • v)

theorem flux_circle_deriv {r t : ℝ} (hr : 0 < r) (T : ℝ)
    {x e v : ℝ → E3} {a b : E3} (hx : HasDerivAt x (v t) t)
    (he : HasDerivAt e ((1/r) • v t + a) t)
    (hv : HasDerivAt v ((-(1/r)) • e t + b) t) :
    HasDerivAt (fun u => fluxCircle r (T-u) (x u) (e u) (v u))
      (r • ((Real.cos ((T-t)/r)-1) • a + Real.sin ((T-t)/r) • b)) t := by
  have hθ : HasDerivAt (fun u => (T-u)/r) (-1/r) t :=
    ((hasDerivAt_id' t).const_sub T).div_const r
  have hc := (hθ.cos.sub_const 1).smul he
  have hs := hθ.sin.smul hv
  refine (hx.add ((hc.add hs).const_smul r)).congr_deriv ?_
  match_scalars
  all_goals first | ring1 | (field_simp; ring)

theorem flux_circle_norm {r : ℝ} (hr : 0 < r) (t : ℝ) (a b : E3) :
    ‖r • ((Real.cos (t/r)-1) • a + Real.sin (t/r) • b)‖ ≤ 3*r*max ‖a‖ ‖b‖ := by
  have hc : ‖Real.cos (t/r)-1‖ ≤ 2 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [Real.neg_one_le_cos (t/r),Real.cos_le_one (t/r)]
  have hs : ‖Real.sin (t/r)‖ ≤ 1 := Real.abs_sin_le_one _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le).trans ?_
  rw [norm_smul,norm_smul]
  have ha := mul_le_mul hc (le_max_left ‖a‖ ‖b‖) (norm_nonneg _) (by norm_num)
  have hb := mul_le_mul hs (le_max_right ‖a‖ ‖b‖) (norm_nonneg _) zero_le_one
  exact (mul_le_mul_of_nonneg_left (add_le_add ha hb) hr.le).trans (by ring_nf; exact le_rfl)

end RemovableSingularityLean.IntrinsicFlux
