/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelLength
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Arclength measure on an oriented polar level

§5. The sign of the angle enters both the arclength
coordinate and its inverse. Its absolute derivative is the original
angular speed, so the substitution holds for either orientation.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

theorem flux_level_measure {a : ℝ ≃o ℝ} {j : ℝ → ℝ} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hj : ∀ t, 0 ≤ j t) (ha : ∀ u, HasDerivAt a (j (ε*u)) u)
    {I : Set ℝ} (hi : MeasurableSet I) (w : ℝ → ℝ≥0∞) :
    let b := fun θ => a (ε*θ)
    MeasurableSet (b '' I) ∧ (∫⁻ t in b '' I, w (ε * a.symm t)) =
      ∫⁻ θ in I, w θ * ENNReal.ofReal (j θ) := by
  intro b
  have he (θ : ℝ) : ε * (ε*θ) = θ := by rcases hε with rfl | rfl <;> simp
  have habs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hinv : Function.LeftInverse (fun t => ε * a.symm t) b := by
    intro θ
    simpa only [b,OrderIso.symm_apply_apply] using he θ
  have hd (θ : ℝ) : HasDerivAt b (j θ * ε) θ := by
    have hu : HasDerivAt (fun u => ε*u) ε θ := by
      simpa only [mul_one] using (hasDerivAt_id' θ).const_mul ε
    have hb := (ha (ε*θ)).comp θ hu
    rw [he] at hb
    exact hb
  have hc : ContinuousOn b I := fun θ _ => (hd θ).continuousAt.continuousWithinAt
  have hb : InjOn b I := hinv.injective.injOn
  refine ⟨hi.image_of_continuousOn_injOn hc hb,?_⟩
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun θ => j θ * ε) hi
    (fun θ _ => (hd θ).hasDerivWithinAt) hb]
  apply lintegral_congr
  intro θ
  have hθ : ε * a.symm (b θ) = θ := hinv θ
  rw [hθ,abs_mul,abs_of_nonneg (hj θ),habs,mul_one,mul_comm]

end RemovableSingularityLean.IntrinsicFlux
