/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.RemovalCriteria.RadialBarrier
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-!
# Gradient of the radial test function

§3. Factor out the radial power after differentiating
the product with the squared cutoff away from the puncture.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open InnerProductSpace
open scoped RealInnerProductSpace

theorem growth_radial_test {x : E3} {ζ : E3 → ℝ} (hx : x ≠ 0)
    (hζ : ContDiff ℝ 1 ζ) (s : ℝ) :
    gradient (fun y => ‖y‖ ^ (s - 2) * ζ y ^ 2) x =
      ‖x‖ ^ (s - 2) • ((((s - 2) * ζ x ^ 2) / ‖x‖ ^ 2) • x +
        (2 * ζ x) • gradient ζ x) := by
  have hd := (hasFDerivAt_radialPower hx (s - 2)).fun_mul
    ((hζ.differentiable one_ne_zero x).hasFDerivAt.pow 2)
  unfold radialPower at hd
  apply ext_inner_right ℝ
  intro w
  rw [inner_gradient_left,hd.fderiv,Real.rpow_sub (norm_pos_iff.mpr hx) (s - 2) 2,
    Real.rpow_two]
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
    show 2 - 1 = (1 : ℕ) from rfl,pow_one,two_smul,real_inner_smul_left,
    inner_add_left,inner_gradient_left]
  ring

end RemovableSingularityLean.RemovalCriteria
