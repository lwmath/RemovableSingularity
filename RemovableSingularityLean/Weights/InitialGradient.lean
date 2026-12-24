/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialWeight
public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tangential logarithmic gradient of the initial weight

§6. The mass term is constant in space. Differentiating with
respect to log radius gives the exact coefficient before projection
onto the tangent plane.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real LocalGeometry OneSidedCurvature
open scoped Topology RealInnerProductSpace

variable {S : Set E3} {x : E3} {α ε M : ℝ}

private theorem initial_profile_deriv (b α ε M t : ℝ) :
    HasDerivAt (fun r : ℝ => b + α * r + -ε * √(1 + (-r - M) ^ 2))
      (α + ε * ((-t - M) / √(1 + (-t - M) ^ 2))) t := by
  have hd : HasDerivAt (fun r : ℝ => 1 + (-r - M) ^ 2) (2 * (-t - M) * -1) t := by
    simpa only [Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((((hasDerivAt_id' t).neg.sub_const M).fun_pow 2).const_add 1)
  convert (((hasDerivAt_id' t).const_mul α).const_add b).add
    ((hd.sqrt (by positivity)).const_mul (-ε)) using 1
  ring

theorem initial_gradient_eq (hs : embedded_surface S) (hx : x ∈ S) (hx0 : x ≠ 0)
    (hm : 0 < initialMass S α ε M) :
    gapBaseGradient S (fun y => log (initialWeight S α ε M y)) x =
      (α + ε * ((logRadius x - M) / √(1 + (logRadius x - M) ^ 2))) •
        gapBaseGradient S (fun y => log ‖y‖) x := by
  let r := fun y : E3 => log ‖y‖
  let w := fun y => log (initialWeight S α ε M y)
  let a := fun t : ℝ => log (initialMass S α ε M)⁻¹ + α * t + -ε * √(1 + (-t - M) ^ 2)
  have he : w =ᶠ[𝓝 x] a ∘ r := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    have hr := rpow_pos_of_pos (norm_pos_iff.mpr hy) α
    unfold w initialWeight initialProfile
    rw [log_mul (mul_pos (inv_pos.mpr hm) hr).ne' (exp_pos _).ne',
      log_mul (inv_pos.mpr hm).ne' hr.ne', log_rpow (norm_pos_iff.mpr hy), log_exp]
    rfl
  have hr : DifferentiableAt ℝ r x :=
    ((contDiffAt_norm ℝ hx0).differentiableAt one_ne_zero).log (norm_ne_zero_iff.mpr hx0)
  have hw := ((initial_profile_deriv (log (initialMass S α ε M)⁻¹) α ε M (r x)).comp_hasFDerivAt
    x hr.hasFDerivAt).congr_of_eventuallyEq he
  have hg : gradient w x =
      (α + ε * ((logRadius x - M) / √(1 + (logRadius x - M) ^ 2))) • gradient r x := by
    rw [gradient, gradient, hw.fderiv, map_smul]
    rfl
  obtain ⟨g,hg'⟩ := hs x hx
  rw [higher_gradient_local hs hx hg' hw.differentiableAt, higher_gradient_local hs hx hg' hr,
    hg, real_inner_smul_right, mul_smul, smul_sub]

theorem initial_radial_le (hs : embedded_surface S) (hx : x ∈ S) (hx0 : x ≠ 0) :
    ‖‖x‖ • gapBaseGradient S (fun y => log ‖y‖) x‖ ≤ 1 := by
  obtain ⟨g,hg⟩ := hs x hx
  have hn := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hd : DifferentiableAt ℝ (‖·‖) x := (contDiffAt_norm ℝ hx0).differentiableAt one_ne_zero
  have hr := hd.hasFDerivAt.log (norm_ne_zero_iff.mpr hx0)
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), higher_gradient_local hs hx hg hr.differentiableAt]
  refine (mul_le_mul_of_nonneg_left (tube_proj_le hn _) (norm_nonneg _)).trans ?_
  change ‖x‖ * ‖gradient (fun y : E3 => log ‖y‖) x‖ ≤ 1
  rw [gradient, LinearIsometryEquiv.norm_map, hr.fderiv, norm_smul, norm_fderiv_norm hd,
    mul_one, Real.norm_eq_abs, abs_inv, abs_norm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0)]

theorem initial_gradient (hs : embedded_surface S) (hx : x ∈ S) (hx0 : x ≠ 0)
    (hε : 0 ≤ ε) (hm : 0 < initialMass S α ε M) :
    ‖‖x‖ • gapBaseGradient S (fun y => log (initialWeight S α ε M y)) x -
      α • (‖x‖ • gapBaseGradient S (fun y => log ‖y‖) x)‖ ≤ ε := by
  let t := logRadius x - M
  have h : |t / √(1 + t ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_one (by positivity)]
    exact le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left zero_le_one)
  rw [initial_gradient_eq hs hx hx0 hm, smul_comm ‖x‖, add_smul, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
  exact (mul_le_of_le_one_right (by positivity) (initial_radial_le hs hx hx0)).trans
    (mul_le_of_le_one_right hε h)

end RemovableSingularityLean.Weights
