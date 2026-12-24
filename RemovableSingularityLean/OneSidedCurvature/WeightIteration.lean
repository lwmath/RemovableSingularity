/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorption and geometric iteration of the two weighted estimates

§4. After substitution the coefficient is
(1 + C) θ. Halving the margin multiplies the error by eight, so that
the new error after contraction is half the previous one. Only the
outer integral of the two controlled terms needs to be finite.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology
open scoped ENNReal

local notation "E" => ENNReal.ofReal

/-- Choose θ after the coefficient of the fourth power is known. -/
theorem weight_choose_theta {C θ₀ : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 < θ₀) :
    ∃ θ ∈ Ioo 0 θ₀, (1 + C) * θ ≤ 1 / 16 := by
  refine ⟨min (θ₀ / 2) (1 / 16 / (1 + C)),⟨by positivity,?_⟩,?_⟩
  · exact (min_le_left _ _).trans_lt (half_lt_self hθ₀)
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 1 + C)).mp (min_le_right _ _)

/-- Substitute the reverse estimate at the intermediate window into
the direct estimate. No cancellation of extended real integrals occurs. -/
theorem weight_contract {C A B r θ : ℝ} {X Y I T M : ℝ≥0∞}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r)
    (hsmall : (1 + C) * θ ≤ 1 / 16)
    (hdir : X ≤ E C * T + E θ * I + E (A / r ^ 3) * M)
    (hrev : T ≤ E θ * Y + E (B / r ^ 3) * M) (hI : I ≤ Y) :
    X ≤ E (1 / 16) * Y + E ((C * B + A) / r ^ 3) * M := by
  refine (hdir.trans (add_le_add_left (add_le_add (mul_le_mul_right hrev _)
    (mul_le_mul_right hI _)) _)).trans ?_
  calc
    _ = E ((1 + C) * θ) * Y + E ((C * B + A) / r ^ 3) * M := by
      rw [add_div, mul_div_assoc]
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_one]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsmall) _) _

/-- A uniform finite bound on the enlarged regions kills the remainder.
The bound may depend on the surface and on the positive height shift. -/
theorem weight_halving {R A : ℝ} {F : ℝ → ℝ≥0∞} {B M : ℝ≥0∞}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : B ≠ ⊤)
    (hbound : ∀ r ∈ Ioc 0 R, F r ≤ B)
    (hstep : ∀ r ∈ Ioc 0 R,
      F r ≤ E (1 / 16) * F (r / 2) + E (A / r ^ 3) * M) :
    F R ≤ E (2 * A / R ^ 3) * M := by
  have h (n : ℕ) : ∀ r ∈ Ioc 0 R,
      F r ≤ E (1 / 16) ^ n * B + E (2 * A / r ^ 3) * M := by
    induction n with
    | zero =>
      intro r hr
      rw [pow_zero,one_mul]
      exact (hbound r hr).trans le_self_add
    | succ n ih =>
      intro r hr
      have hr' : r / 2 ∈ Ioc 0 R := ⟨half_pos hr.1,(half_le_self hr.1.le).trans hr.2⟩
      refine (hstep r hr).trans ((add_le_add_left (mul_le_mul_right (ih _ hr') _) _).trans_eq ?_)
      have hp := hr.1
      have hc : E (1 / 16) * E (2 * A / (r / 2) ^ 3) + E (A / r ^ 3) =
          E (2 * A / r ^ 3) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring
      rw [mul_add,← mul_assoc _ (E (2 * A / (r / 2) ^ 3)) _,
        add_assoc,← add_mul,hc,pow_succ' _ n,mul_assoc]
  have hq : E (1 / 16) < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num
  have ht := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hB)
  have he := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ht.add (tendsto_const_nhds (x := E (2 * A / R ^ 3) * M))) fun n => h n R ⟨hR,le_rfl⟩
  simpa only [zero_mul,zero_add] using he

end RemovableSingularityLean.OneSidedCurvature
