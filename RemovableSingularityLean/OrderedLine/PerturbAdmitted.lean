/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbDelay
public import RemovableSingularityLean.OrderedLine.PerturbCrossing
public import RemovableSingularityLean.OrderedLine.OperatorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial means under a signed shift of the bias

The delayed entry contains every earlier label of the original
entry, including the same fraction of the incoming atom. After scaling
the old weights by `exp (-δ)` all unmatched weights are nonnegative.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset ι} {i j : ι} {p q : ι → ℝ} {m n : ℝ → ℝ} {V W : ℝ → E}
  {δ r : ℝ} {u v : Bias}

private theorem normalized_mean_change {a b : ℝ} {A B : E}
    (ha : 0 < a) (hb : 0 < b) (hA : ‖A‖ ≤ 1)
    (h : ‖b • B - exp (-δ) • a • A‖ ≤ b - exp (-δ) * a) :
    log a - log b ≤ δ ∧ ‖A - B‖ ≤ 2 * (log b - log a + δ) := by
  have hh := (norm_nonneg _).trans h
  have he := log_le_log (mul_pos (exp_pos _) ha) (sub_nonneg.mp hh)
  rw [log_mul (exp_pos _).ne' ha.ne', log_exp] at he
  refine ⟨by linarith only [he], ?_⟩
  have hn : ‖b • (B - A)‖ ≤ 2 * (b - exp (-δ) * a) := by
    have hu : b • (B - A) = (b • B - exp (-δ) • a • A) - (b - exp (-δ) * a) • A := by
      rw [smul_sub, sub_smul, smul_smul, sub_sub_sub_cancel_right]
    rw [hu]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh, two_mul]
    exact add_le_add h (mul_le_of_le_one_right hh hA)
  rw [norm_smul, Real.norm_of_nonneg hb.le, norm_sub_rev] at hn
  have he' := add_one_le_exp (-δ + log a - log b)
  rw [exp_sub, exp_add, exp_log ha, exp_log hb, le_div_iff₀ hb] at he'
  rw [← mul_le_mul_iff_right₀ hb]
  linarith only [hn, he']

private theorem norm_smul_change {A B : E} (hA : ‖A‖ ≤ 1) (hAB : A = B)
    {a b : ℝ} (h : exp (-δ) * a ≤ b) :
    ‖b • B - exp (-δ) • a • A‖ ≤ b - exp (-δ) * a := by
  rw [← hAB, smul_smul, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr h) hA

variable (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i)
  (hp : Set.InjOn p s) (hq : Set.InjOn q s)
  (hm : ∀ z ∈ s.image p, 0 < m z) (hn : ∀ z ∈ s.image q, 0 < n z)
  (hδ : 0 ≤ δ) (ho : ∀ a ∈ s, ∀ b ∈ s, p a < p b ↔ q a < q b)
  (hw : ∀ z ∈ s, log (m (p z)) - log (n (q z)) ≤ δ)
  (hd : ∀ z ∈ s, z ≠ i → |log |p z - p i| - log (|q z - q i|)| ≤ δ)
  (hs : delaysSide (p i) (p j) δ u v)
  (hV : ∀ z ∈ s, ‖V (p z)‖ ≤ 1) (hVW : ∀ z ∈ s, V (p z) = W (q z))

include hi hj hne hp hq hm hn hδ ho hw hd hs hV hVW in
theorem delayed_entryMean_le (hr : 0 ≤ r) :
    let a := entryMass (s.image p) m (p i) (p j) u (m (p j) * r)
    let b := entryMass (s.image q) n (q i) (q j) v (n (q j) * r)
    let A := entryMean (s.image p) m V (p i) (p j) u (m (p j) * r)
    let B := entryMean (s.image q) n W (q i) (q j) v (n (q j) * r)
    log a - log b ≤ δ ∧ ‖A - B‖ ≤ 2 * (log b - log a + δ) := by
  intro a b A B
  have hpi := mem_image_of_mem p hi
  have hqi := mem_image_of_mem q hi
  have hpj := mem_image_of_mem p hj
  have hqj := mem_image_of_mem q hj
  have hp' : p j ≠ p i := fun e => hne (hp hj hi e)
  have hq' : q j ≠ q i := fun e => hne (hq hj hi e)
  have h₁ := mul_nonneg (hm _ hpj).le hr
  have h₂ := mul_nonneg (hn _ hqj).le hr
  have ha : 0 < a := entryMass_pos hm hpi hp' u h₁
  have hb : 0 < b := entryMass_pos hn hqi hq' v h₂
  have hV' : ∀ z ∈ s.image p, ‖V z‖ ≤ 1 := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hz
    exact hV l hl
  have hA : ‖A‖ ≤ 1 := norm_entryMean_le hm hpi hV' hpj hp' u h₁
  have he (l : ι) (hl : l ∈ s) : exp (-δ) * m (p l) ≤ n (q l) := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact le_exp_mul_of_log_sub_le (hm _ (mem_image_of_mem p hl))
      (hn _ (mem_image_of_mem q hl)) (hw l hl)
  refine normalized_mean_change ha hb hA ?_
  unfold A B entryMean
  rw [smul_inv_smul₀ hb.ne', smul_inv_smul₀ ha.ne', smul_add, add_sub_add_comm]
  unfold a b entryMass
  rw [mul_add, add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp only [preceding, sum_filter, sum_image hp, sum_image hq]
    rw [Finset.smul_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
    by_cases h : entryTime (p i) (p l) u < entryTime (p i) (p j) u
    · have h' := delayed_preceding hi hj hne hp hq hδ ho hd hs hl h
      simp only [ite_eq_left h, ite_eq_left h']
      exact norm_smul_change (hV l hl) (hVW l hl) (he l hl)
    · simp only [ite_eq_right h, smul_zero, sub_zero, mul_zero]
      split
      · rw [← hVW l hl, norm_smul, Real.norm_of_nonneg (hn _ (mem_image_of_mem q hl)).le]
        exact mul_le_of_le_one_right (hn _ (mem_image_of_mem q hl)).le (hV l hl)
      · rw [norm_zero]
  · exact norm_smul_change (hV j hj) (hVW j hj)
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (he j hj) hr)

end RemovableSingularityLean.OrderedLine
