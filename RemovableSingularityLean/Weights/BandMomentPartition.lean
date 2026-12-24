/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCore
public import RemovableSingularityLean.RemovalCriteria.GrowthPower
import RemovableSingularityLean.Weights.BandTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quadratic cutoffs for the annular tests

§7. Consecutive dyadic levels carry complementary sine and
cosine weights. Their derivatives vanish at both ends, including
any whole level of positive surface area.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set RemovalCriteria
open scoped ContDiff

private theorem band_moment_dyadic :
    ∃ (p : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ p ∧ 0 < C ∧
      (∀ u, 0 ≤ p u ∧ |deriv p u| ≤ C ∧
        (log 2 ≤ |u| → p u = 0 ∧ deriv p u = 0)) ∧
      ∀ u ∈ Icc (0:ℝ) (log 2), p u^2 + p (u-log 2)^2 = 1 := by
  obtain ⟨f,hf,hm,hl,hr,_⟩ := band_transition
  have hd : 0 < log 2 := log_pos one_lt_two
  let a := fun x => π/2 * f (x / log 2)
  let p := fun x => sin (a x) * cos (a (x-log 2))
  have ha : ContDiff ℝ ∞ a :=
    contDiff_const.mul (hf.comp (contDiff_id.div_const _))
  have hp : ContDiff ℝ ∞ p :=
    (contDiff_sin.comp ha).mul (contDiff_cos.comp (ha.comp (contDiff_id.sub contDiff_const)))
  have h₀ (x) : 0 ≤ a x ∧ a x ≤ π/2 := by
    have hu : 0 ≤ f (x/log 2) := by
      rcases le_total (x/log 2) (-1) with h|h
      · exact le_of_eq (hl _ h).symm
      exact (hl _ le_rfl).symm.le.trans (hm h)
    have hv : f (x/log 2) ≤ 1 := by
      rcases le_total 0 (x/log 2) with h|h
      · exact (hr _ h).le
      exact (hm h).trans (hr _ le_rfl).le
    exact ⟨mul_nonneg (half_pos pi_pos).le hu,mul_le_of_le_one_right (half_pos pi_pos).le hv⟩
  have hn (x) : 0 ≤ p x := mul_nonneg
    (sin_nonneg_of_nonneg_of_le_pi (h₀ x).1 ((h₀ x).2.trans (half_le_self pi_pos.le)))
    (cos_nonneg_of_neg_pi_div_two_le_of_le
      ((neg_nonpos.mpr (half_pos pi_pos).le).trans (h₀ _).1) (h₀ _).2)
  have hlo (x) (hx : x ≤ -log 2) : a x = 0 := by
    rw [show a x = π/2 * f (x / log 2) by rfl,hl _ ((div_le_iff₀ hd).mpr (by simpa using hx)),mul_zero]
  have hhi (x) (hx : 0 ≤ x) : a x = π/2 := by
    unfold a
    rw [hr _ (div_nonneg hx hd.le),mul_one]
  have hz (x) (hx : log 2 ≤ |x|) : p x = 0 ∧ deriv p x = 0 := by
    have h : p x = 0 := by
      rcases le_abs.mp hx with h|h
      · simp [p,hhi _ (sub_nonneg.mpr h)]
      simp [p,hlo _ (by linarith only [h] : x ≤ -log 2)]
    exact ⟨h,(show IsLocalMin p x from Filter.Eventually.of_forall fun y => h.le.trans (hn y)).deriv_eq_zero⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -log 2) (b := log 2)).exists_bound_of_continuousOn
    (hp.continuous_deriv (by decide)).continuousOn
  refine ⟨p,max 1 C,hp,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_,?_⟩
  · intro x
    refine ⟨hn x,?_,hz x⟩
    by_cases h : log 2 ≤ |x|
    · rw [(hz x h).2,abs_zero]
      exact zero_le_one.trans (le_max_left _ _)
    simpa only [Real.norm_eq_abs] using (hC x (abs_le.mp (le_of_not_ge h))).trans (le_max_right 1 _)
  intro x hx
  simp only [p,hhi x hx.1,hlo _ (by linarith only [hx.2] : x-log 2-log 2 ≤ -log 2),
    sin_pi_div_two,cos_zero,one_mul,mul_one]
  rw [add_comm,sin_sq_add_cos_sq]

theorem band_moment_partition :
    ∃ (p : ℝ → ℝ) (B : ℝ), ContDiff ℝ ∞ p ∧ 0 < B ∧
    ∀ M : ℝ, 0 ≤ M → ∃ N : ℕ, ∀ {S : Set E3} {δ : ℕ → ℝ} {j : ℕ},
      ∀ x ∈ countCore S M δ j,
      let u := fun n => logRadius x - initialScale n
      (∑ n ∈ Finset.range N, p (u n)^2) = 1 ∧
      (∑ n ∈ Finset.range N, deriv p (u n)^2) ≤ B ∧
      ∀ n : ℕ, 0 ≤ p (u n) ∧ (p (u n) ≠ 0 ∨ deriv p (u n) ≠ 0 →
        growthRadius n / 2 < ‖x‖ ∧ ‖x‖ < 2 * growthRadius n) := by
  obtain ⟨p,C,hp,hC,hb,hpair⟩ := band_moment_dyadic
  refine ⟨p,2*C^2,hp,by positivity,?_⟩
  intro M hM
  have hd : 0 < log 2 := log_pos one_lt_two
  obtain ⟨N,hN⟩ := exists_nat_gt (3*M/2 / log 2)
  refine ⟨N+1,?_⟩
  intro S δ j x hx u
  obtain ⟨hx₀,h₁,h₂⟩ := count_band_subset M j hx.1.2
  let k := ⌊logRadius x / log 2⌋₊
  have hk : (k : ℝ)*log 2 ≤ logRadius x :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith only [h₁,hM]) hd.le))
  have hk' : logRadius x < ((k : ℝ)+1)*log 2 :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hkn : k < N := by
    exact_mod_cast (((le_div_iff₀ hd).mpr hk).trans_lt
      ((div_lt_div_of_pos_right (by linarith only [h₂] : logRadius x < 3*M/2) hd).trans hN))
  have hsub : ({k,k+1} : Finset ℕ) ⊆ Finset.range (N+1) := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hkn,Nat.lt_succ_of_lt hkn]
  have hz (n : ℕ) (hn : n ∉ ({k,k+1} : Finset ℕ)) : p (u n) = 0 ∧ deriv p (u n) = 0 := by
    apply (hb _).2.2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    unfold u initialScale
    by_cases h : n < k
    · have h' : (n : ℝ)+1 ≤ k := by exact_mod_cast h
      exact le_abs.mpr (Or.inl (by linarith only [hk,mul_le_mul_of_nonneg_right h' hd.le]))
    have h' : (k : ℝ)+2 ≤ n := by exact_mod_cast (show k+2 ≤ n by omega)
    exact le_abs.mpr (Or.inr (by linarith only [hk',mul_le_mul_of_nonneg_right h' hd.le]))
  refine ⟨?_,?_,?_⟩
  · rw [← Finset.sum_subset hsub (fun n _ hn => by rw [(hz n hn).1];norm_num),
      Finset.sum_insert (by simp),Finset.sum_singleton]
    have hu : u k ∈ Icc 0 (log 2) := by
      unfold u initialScale
      exact ⟨sub_nonneg.mpr hk,by linarith only [hk']⟩
    rw [show u (k+1) = u k-log 2 by unfold u initialScale;push_cast;ring]
    exact hpair _ hu
  · rw [← Finset.sum_subset hsub (fun n _ hn => by rw [(hz n hn).2];norm_num),
      Finset.sum_insert (by simp),Finset.sum_singleton,two_mul]
    exact add_le_add (sq_le_sq.mpr ((hb _).2.1.trans (le_abs_self _)))
      (sq_le_sq.mpr ((hb _).2.1.trans (le_abs_self _)))
  intro n
  refine ⟨(hb _).1,fun h => ?_⟩
  have hu : |u n| < log 2 := lt_of_not_ge fun H => by
    obtain ⟨h₁,h₂⟩ := (hb _).2.2 H
    exact h.elim (fun h => h h₁) (fun h => h h₂)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
  unfold u initialScale logRadius at h₁ h₂
  have hR : 0 < growthRadius n := exp_pos _
  constructor
  · apply (log_lt_log_iff (half_pos hR) hx₀).mp
    rw [log_div hR.ne' two_ne_zero,growthRadius,log_exp]
    linarith only [h₂]
  apply (log_lt_log_iff hx₀ (mul_pos zero_lt_two hR)).mp
  rw [log_mul two_ne_zero hR.ne',growthRadius,log_exp]
  linarith only [h₁]

end RemovableSingularityLean.Weights
