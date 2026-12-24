/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Lifting the phase of a loop close to a rotation

§3. Dividing by the reference rotation puts the quotient
in the open disk of radius one about one. Its principal argument is
continuous and periodic, so only the rotation contributes to the
increment of the lifted phase.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

private theorem index_phase_product (q c : ℂ) (a : ℝ) :
    ((‖q‖ * ‖c‖ : ℝ) : ℂ) * Complex.exp (((q.arg + c.arg + a : ℝ) : ℂ) * Complex.I) =
      q * (c * Complex.exp ((a : ℂ) * Complex.I)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul,
    Complex.exp_add, Complex.exp_add]
  calc
    _ = ((‖q‖ : ℂ) * Complex.exp ((q.arg : ℂ) * Complex.I)) *
        (((‖c‖ : ℂ) * Complex.exp ((c.arg : ℂ) * Complex.I)) *
          Complex.exp ((a : ℂ) * Complex.I)) := by ac_rfl
    _ = _ := by rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]

/-- A loop staying strictly closer to a rotating vector than the length
of that vector has a continuous real phase gaining exactly the same
integer number of turns in each period. -/
theorem index_phase {P : ℝ → ℂ} {c : ℂ} {k : ℤ} (hc : c ≠ 0) (hp : Continuous P)
    (hper : ∀ t, P (t + 2 * Real.pi) = P t)
    (hnear : ∀ t, ‖P t - c * Complex.exp (((k : ℂ) * (t : ℂ)) * Complex.I)‖ < ‖c‖) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t, P t ≠ 0 ∧ P t = (‖P t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      ∀ t : ℝ, θ (t + 2 * Real.pi) = θ t + (k : ℝ) * (2 * Real.pi) := by
  let z := fun t : ℝ => Complex.exp (((k : ℂ) * (t : ℂ)) * Complex.I)
  let Q := fun t => P t / (c * z t)
  have hz (t : ℝ) : c * z t ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
  have hnorm (t : ℝ) : ‖c * z t‖ = ‖c‖ := by
    unfold z
    rw [norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hQ (t : ℝ) : Q t ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    unfold Q
    rw [Metric.mem_ball, dist_eq_norm, div_sub_one (hz t), norm_div, hnorm]
    exact (div_lt_one (norm_pos_iff.mpr hc)).mpr (hnear t)
  refine ⟨fun t => (Q t).arg + c.arg + (k : ℝ) * t, ?_, ?_, ?_⟩
  · have hcont : Continuous z :=
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
    have hdiv : Continuous Q := hp.div (continuous_const.mul hcont) hz
    have harg : Continuous (fun t => (Q t).arg) :=
      continuous_iff_continuousAt.mpr fun t =>
        (Complex.continuousAt_arg (hQ t)).comp hdiv.continuousAt
    exact (harg.add continuous_const).add (continuous_const.mul continuous_id)
  · intro t
    have he : Q t * (c * z t) = P t := div_mul_cancel₀ _ (hz t)
    have hm : ‖P t‖ = ‖Q t‖ * ‖c‖ := by
      exact (congrArg norm he.symm).trans ((norm_mul _ _).trans (congrArg (‖Q t‖ * ·) (hnorm t)))
    refine ⟨he ▸ mul_ne_zero (Complex.slitPlane_ne_zero (hQ t)) (hz t), ?_⟩
    rw [hm, index_phase_product, Complex.ofReal_mul, Complex.ofReal_intCast]
    exact he.symm
  · intro t
    have hzper : z (t + 2 * Real.pi) = z t := by
      unfold z
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add, add_mul,
        Complex.exp_add, mul_assoc (k : ℂ) (2 * (Real.pi : ℂ)) Complex.I,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hQper : Q (t + 2 * Real.pi) = Q t := by
      unfold Q
      rw [hper, hzper]
    dsimp only
    rw [hQper, mul_add, ← add_assoc]

end RemovableSingularityLean.FiniteGenus
