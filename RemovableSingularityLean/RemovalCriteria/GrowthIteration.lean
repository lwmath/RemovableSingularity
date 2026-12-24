/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Geometric growth from the annular cutoff inequality

§3. A single large term makes every subsequent partial sum
large enough to absorb the fixed cutoff cost. The recurrence then
bounds each term below by a positive multiple of its preceding sum.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter

theorem growth_iteration {b : ℕ → ℝ} {j₀ : ℕ} {s C K : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hs : 0 < s) (hC : 0 < C)
    (hrec : ∀ᶠ j in atTop, s * (∑ i ∈ Finset.Ico j₀ j, b i) ≤ K + C * b j)
    (hu : ∀ B : ℝ, ∃ i : ℕ, j₀ ≤ i ∧ B < b i) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * (1 + s / (2 * C)) ^ j ≤ b j := by
  let S := fun j => ∑ i ∈ Finset.Ico j₀ j, b i
  let q := s / (2 * C)
  have hden := mul_pos zero_lt_two hC
  have hq : 0 < q := div_pos hs hden
  have hR : 0 < 1 + q := add_pos zero_lt_one hq
  obtain ⟨i,hi,hbig⟩ := hu (max 0 (2 * K / s))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hrec.and (eventually_gt_atTop i))
  have hsum (j : ℕ) (hj : N ≤ j) : b i ≤ S j :=
    Finset.single_le_sum (fun k _ => hb k) (Finset.mem_Ico.mpr ⟨hi,(hN j hj).2⟩)
  have hstep (j : ℕ) (hj : N ≤ j) : q * S j ≤ b j := by
    have H := (hN j hj).1
    change s * S j ≤ K + C * b j at H
    have hcut := (div_lt_iff₀ hs).mp
      (((le_max_right _ _).trans_lt hbig).trans_le (hsum j hj))
    unfold q
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hden).mpr (by linarith only [H,hcut])
  let a := b i / (1 + q) ^ N
  have ha : 0 < a := div_pos ((le_max_left _ _).trans_lt hbig) (pow_pos hR _)
  have hiter (j : ℕ) (hj : N ≤ j) : a * (1 + q) ^ j ≤ S j := by
    induction j, hj using Nat.le_induction with
    | base =>
      unfold a
      rw [div_mul_cancel₀ _ (pow_pos hR N).ne']
      exact hsum N le_rfl
    | succ j hj ih =>
      have hadd : S (j + 1) = S j + b j :=
        Finset.sum_Ico_succ_top (hi.trans (hN j hj).2.le) b
      rw [pow_succ,← mul_assoc,hadd]
      refine (mul_le_mul_of_nonneg_right ih hR.le).trans ?_
      rw [mul_add,mul_one,mul_comm (S j) q]
      exact add_le_add le_rfl (hstep j hj)
  refine ⟨q * a,mul_pos hq ha,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro j hj
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hiter j hj) hq.le).trans (hstep j hj)

end RemovableSingularityLean.RemovalCriteria
