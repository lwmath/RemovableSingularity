/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentComparison
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic slope and interface variation of the profile

§7. The derivative of the
slope is in logarithmic radius. The jump of the profile is controlled
by the logarithmic jump of the corrected radius on each interface.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set
open scoped ContDiff

variable {φ : ℝ → ℝ} {a η s t u v : ℝ}

@[expose] noncomputable def bandMomentSlope (φ : ℝ → ℝ) (η t s : ℝ) : ℝ :=
  η/2 * (1 + φ (η/32 * (log s - log t)))

theorem band_moment_slope (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (t s : ℝ) :
    η/2 ≤ bandMomentSlope φ η t s ∧ bandMomentSlope φ η t s ≤ η := by
  obtain ⟨hl',hu⟩ := (band_primitive_bounds hc hmon hl hr).1 (η/32 * (log s - log t))
  unfold bandMomentSlope
  constructor <;> linarith only [mul_nonneg hη.le hl', mul_le_mul_of_nonneg_left hu hη.le]

theorem band_moment_slope_deriv (hc : ContDiff ℝ ∞ φ)
    (hmon : Monotone φ) (hd : ∀ x, deriv φ x ≤ 2) (η t w : ℝ) :
    let b' := η^2/64 * deriv φ (η/32 * (w - log t))
    HasDerivAt (fun z => bandMomentSlope φ η t (exp z)) b' w ∧
      0 ≤ b' ∧ b' ≤ η^2/32 := by
  intro b'
  have hf := (hc.differentiable (by simp) (η/32 * (w - log t))).hasDerivAt
  have he := ((hasDerivAt_id' w).sub_const (log t)).const_mul (η/32)
  constructor
  · simp only [bandMomentSlope,log_exp]
    convert (((hf.comp w he).const_add 1).const_mul (η/2)) using 1
    · rfl
    unfold b'
    ring
  unfold b'
  exact ⟨mul_nonneg (by positivity) hmon.deriv_nonneg,
    (mul_le_mul_of_nonneg_left (hd _) (by positivity : 0 ≤ η^2/64)).trans_eq (by ring)⟩

/-- The factor on differentiating ψ b in the radial flux. -/
theorem band_moment_flux_slope (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hd : ∀ x, deriv φ x ≤ 2) (hη : 0 < η) (t w : ℝ) :
    let b := bandMomentSlope φ η t (exp w)
    let b' := η^2/64 * deriv φ (η/32 * (w - log t))
    HasDerivAt (fun z => bandPsi φ η t (exp z) * bandMomentSlope φ η t (exp z))
      (-(b^2-b') * bandPsi φ η t (exp w)) w ∧ 3/4 * b^2 ≤ b^2 - b' := by
  intro b b'
  obtain ⟨hb,_,hb'⟩ := band_moment_slope_deriv hc hmon hd η t w
  have hψ := (band_psi_deriv hc η t w).exp
  have hpos (x : ℝ) : 0 < bandPsi φ η t x := exp_pos _
  simp only [exp_log (hpos _)] at hψ
  have he : -(η/2) * (1 + φ (η/32 * (w - log t))) = -b := by
    simp only [b,bandMomentSlope,log_exp,neg_mul]
  rw [he] at hψ
  constructor
  · convert hψ.mul hb using 1
    change -(b^2-b') * bandPsi φ η t (exp w) =
      bandPsi φ η t (exp w) * -b * b + bandPsi φ η t (exp w) * b'
    ring
  have hlo : η/2 ≤ b := (band_moment_slope hc hmon hl hr hη t (exp w)).1
  have hh : b' ≤ η^2/32 := hb'
  linarith only [hh,pow_le_pow_left₀ (half_pos hη).le hlo 2,sq_nonneg b]

theorem band_moment_slope_jump (hc : ContDiff ℝ ∞ φ)
    (hmon : Monotone φ) (hd : ∀ x, deriv φ x ≤ 2) (hu : 0 < u) (hv : 0 < v) (η t : ℝ) :
    |bandMomentSlope φ η t u - bandMomentSlope φ η t v| ≤ η^2/32 * |log u - log v| := by
  let f := fun z => bandMomentSlope φ η t (exp z)
  let d := fun z => η^2/64 * deriv φ (η/32 * (z - log t))
  have hf (w) (_ : w ∈ (univ : Set ℝ)) : HasDerivWithinAt f (d w) univ w :=
    (band_moment_slope_deriv hc hmon hd η t w).1.hasDerivWithinAt
  have hb (w) (_ : w ∈ (univ : Set ℝ)) : ‖d w‖ ≤ η^2/32 := by
    obtain ⟨_,hl,hr⟩ := band_moment_slope_deriv hc hmon hd η t w
    exact (Real.norm_of_nonneg hl).trans_le hr
  simpa only [Real.norm_eq_abs,f,exp_log hu,exp_log hv] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ (log v)) (mem_univ (log u))

theorem band_moment_profile_jump (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hη : 0 < η) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v)
    (hu' : |log u - log s| ≤ a) (hv' : |log v - log s| ≤ a) (t : ℝ) :
    |bandPsi φ η t u - bandPsi φ η t v| ≤
      η * |log u - log v| * (exp (η*a) * bandPsi φ η t s) := by
  let ψ := bandPsi φ η t
  have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : |log x - log s| ≤ a) :
      ψ x - ψ y ≤ η * |log x - log y| * (exp (η*a) * ψ s) := by
    let z := η * |log x - log y|
    have hp : 0 < ψ x := exp_pos _
    have hxy : ψ x ≤ exp z * ψ y :=
      band_psi_log_ratio hc hmon hl hr hη hx hy le_rfl t
    have h₀ : (1-z) * ψ x ≤ ψ y := by
      have he : 1-z ≤ exp (-z) := by linarith only [add_one_le_exp (-z)]
      refine (mul_le_mul_of_nonneg_right he hp.le).trans ?_
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
      exact hxy
    have h₁ : ψ x ≤ exp (η*a) * ψ s := band_psi_log_ratio hc hmon hl hr hη hx hs hx' t
    exact le_trans (by linarith only [h₀] : ψ x - ψ y ≤ z * ψ x)
      (mul_le_mul_of_nonneg_left h₁ (by unfold z; positivity))
  rw [abs_sub_le_iff]
  exact ⟨h u v hu hv hu', by rw [abs_sub_comm (log u)]; exact h v u hv hu hv'⟩

end RemovableSingularityLean.Weights
