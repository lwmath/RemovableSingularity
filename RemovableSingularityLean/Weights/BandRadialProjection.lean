/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRaise
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Projection of the logarithmic radial derivative

§6. Pull back the derivative of the logarithmic radius to the surface.
A retraction with tangential differential identifies the scaled derivative
with the projection of the unit radial vector.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real LocalGeometry OneSidedCurvature
open scoped Topology RealInnerProductSpace

private theorem band_log_norm_deriv {x : E3} (h0 : 0 < ‖x‖) :
    HasFDerivAt (fun z : E3 => log ‖z‖) (innerSL ℝ ((‖x‖ ^ 2)⁻¹ • x)) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.log
    (sq_pos_of_pos h0).ne').const_smul (1/2 : ℝ)
  convert h using 1
  · funext z
    change log ‖z‖ = 1 / 2 * log (‖z‖ ^ 2)
    rw [log_pow, Nat.cast_ofNat]
    ring
  · ext w
    simp only [two_smul, add_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring

theorem band_radial_pullback {S : Set E3} {p : E3 → E3} {x : E3}
    (hs : embedded_surface S) (hp : DifferentiableAt ℝ p x)
    (hm : ∀ᶠ z in 𝓝 x, p z ∈ S) (h0 : 0 < ‖p x‖) :
    (innerSL ℝ (gapBaseGradient S (fun z => log ‖z‖) (p x))).comp (fderiv ℝ p x) =
      (innerSL ℝ ((‖p x‖ ^ 2)⁻¹ • p x)).comp (fderiv ℝ p x) := by
  have hr := band_log_norm_deriv h0
  exact (band_pullback hs hp hm hr.differentiableAt.differentiableWithinAt).unique
    (hr.comp x hp.hasFDerivAt)

theorem band_radial_projection {S : Set E3} {x : E3} (hs : embedded_surface S)
    (hx : x ∈ S) (h0 : 0 < ‖x‖) :
    bandR S x = svProj (gapBaseNormal S x x) (‖x‖⁻¹ • x) := by
  obtain ⟨p,hpx,_,hm,he,hd⟩ := band_retract hs hx h0
  have hr := (band_log_norm_deriv (x := p x) (by rwa [hpx])).comp x hd
  have hu := band_raise_surface hs hpx hm he hd (f := fun z => log ‖z‖) hr
  have hproj (n v : E3) : (innerSL ℝ v).comp (svProj n) = innerSL ℝ (svProj n v) := by
    ext w
    exact (tube_proj_inner n v w).symm
  unfold bandR
  rw [← hu, hpx, hproj, band_raise_inner, ← map_smul, smul_smul, sq, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]

end RemovableSingularityLean.Weights
