/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandExponent
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The contraction in the final weighted space

§7. Bound the mean gap gradient separately at each step.
The error from the old field and the terminal field is summed in the
same norm before the scale is chosen.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Weights Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α c ζ r : ℝ} {Γ X : E} {N : ℕ}

private theorem radial_mean_bound {Y : E} (hr : 0 ≤ r)
    (hy : ‖Y‖ ^ 2 ≤ ⟪Γ,Y⟫ + r ^ 2) : ‖Y‖ ≤ ‖Γ‖ + r := by
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h (show 0 < ‖Y‖ from
    lt_of_le_of_lt (by positivity) h)
  have he := mul_le_mul_of_nonneg_left (show r ≤ ‖Y‖ by linarith [norm_nonneg Γ]) hr
  nlinarith only [hh,he,hy,real_inner_le_norm Γ Y]

theorem radial_iteration {Z I Y R : ℕ → E} {δ : ℕ → ℝ}
    (ha : 0 ≤ α) (hc : 0 ≤ c) (hu : c ≤ 1) (hz : 0 ≤ ζ) (hr : 0 ≤ r)
    (hd : ∀ i < N, 0 ≤ δ i)
    (hrec : ∀ i < N, Z (i+1) = Z i - c • I i +
      (c * bandExponent α c i) • Y i + R i)
    (hop : ∀ i < N, ‖Z i - c • I i‖ + ‖R i‖ ≤ (1+c*ζ)*‖Z i‖ + δ i)
    (hgap : ∀ i < N, ‖Y i‖ ^ 2 ≤ ⟪Γ,Y i⟫ + r ^ 2) :
    ‖Z N‖ ≤ exp (ζ*N*c) * (‖Z 0‖ + (∑ i ∈ Finset.range N, δ i) +
      (α - bandExponent α c N) * (‖Γ‖ + r)) := by
  have ht (i : ℕ) : 0 ≤ c * bandExponent α c i :=
    mul_nonneg hc (mul_nonneg ha (pow_nonneg (sub_nonneg.mpr hu) _))
  let D := fun i => δ i + c * bandExponent α c i * (‖Γ‖ + r)
  have hD (i) (hi : i < N) : 0 ≤ D i :=
    add_nonneg (hd i hi) (mul_nonneg (ht i) (by positivity))
  have step (i) (hi : i < N) : ‖Z (i+1)‖ ≤ exp (c*ζ) * ‖Z i‖ + D i := by
    rw [hrec i hi]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_smul,Real.norm_of_nonneg (ht i)]
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c*ζ)) (norm_nonneg (Z i))
    have hg := mul_le_mul_of_nonneg_left (radial_mean_bound hr (hgap i hi)) (ht i)
    unfold D
    linarith only [hop i hi,he,hg]
  have aux (n : ℕ) (hn : n ≤ N) : ‖Z n‖ ≤ exp (c*ζ)^n *
      (‖Z 0‖ + ∑ i ∈ Finset.range n, D i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : 1 ≤ exp (c*ζ)^(n+1) := one_le_pow₀ (one_le_exp_iff.mpr (mul_nonneg hc hz))
      have hd' := le_mul_of_one_le_left (hD n hn) he
      have hh := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) (exp_pos (c*ζ)).le
      refine (step n hn).trans ((add_le_add hh hd').trans_eq ?_)
      rw [Finset.sum_range_succ,pow_succ]
      ring
  have h := aux N le_rfl
  rw [← exp_nat_mul,show (N:ℝ)*(c*ζ) = ζ*N*c by ring] at h
  unfold D at h
  rw [Finset.sum_add_distrib,← Finset.sum_mul,band_exponent_sum,← add_assoc] at h
  exact h

end RemovableSingularityLean.StableRemoval
