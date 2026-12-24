/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OrderedLine.PerturbCrossing

/-!
# Comparing first crossings with separate mass and position errors

§6. Dilating the crossing time by exp (δ / θ) admits all
previous labels. This tolerates a log position error of δ / θ
and a log mass error of δ, for every positive exponent θ.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset Real OrderedLine

variable {s : Finset ℝ} {a a' m m' : ℝ → ℝ} {θ δ : ℝ} {i : ℝ}

private theorem band_uniform_crossing_one (hi : i ∈ s) (ha : Set.InjOn a s)
    (ha' : Set.InjOn a' s) (h0 : a i = 0) (h0' : a' i = 0)
    (hside : ∀ y ∈ s, y ≠ i → (0 < a y ↔ 0 < a' y))
    (hm : ∀ y ∈ s.image a, 0 < m y) (hm' : ∀ y ∈ s.image a', 0 < m' y)
    (hw : ∀ y ∈ s, log (m (a y)) - log (m' (a' y)) ≤ δ)
    (hd : ∀ y ∈ s, y ≠ i → log |a' y| - log |a y| ≤ δ / θ)
    (hθ : 0 < θ) (u : Bias) (v : ℝ) :
    log (firstCrossing hm' (mem_image.mpr ⟨i, hi, h0'⟩) hθ u v) -
      log (firstCrossing hm (mem_image.mpr ⟨i, hi, h0⟩) hθ u v) ≤ δ / θ := by
  have hc : 0 ∈ s.image a := mem_image.mpr ⟨i, hi, h0⟩
  have hc' : 0 ∈ s.image a' := mem_image.mpr ⟨i, hi, h0'⟩
  let t := firstCrossing hm hc hθ u v
  have ht := (firstCrossing_isLeast hm hc hθ u v).1
  have he (y) (hy : y ∈ s) : entryTime 0 (a' y) u ≤ exp (δ / θ) * entryTime 0 (a y) u := by
    by_cases h : y = i
    · rw [h, h0, h0', entryTime_self, mul_zero]
    exact entryTime_le_exp_mul_of_side (fun e => h (ha hy hi (e.trans h0.symm)))
      (fun e => h (ha' hy hi (e.trans h0'.symm))) (hside y hy h)
      (by simpa only [sub_zero] using hd y hy h) u
  have hmass : intervalMass (s.image a) m 0 u t ≤
      exp δ * intervalMass (s.image a') m' 0 u (exp (δ / θ) * t) := by
    rw [intervalMass_eq_sum_entries _ _ _ _ ht.1.le,
      intervalMass_eq_sum_entries _ _ _ _ (mul_nonneg (exp_pos _).le ht.1.le),
      sum_filter, sum_filter, sum_image ha, sum_image ha', mul_sum]
    refine sum_le_sum fun y hy => ?_
    have hp := hm' _ (mem_image_of_mem a' hy)
    by_cases h : entryTime 0 (a y) u ≤ t
    · have h' := (he y hy).trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)
      rw [ite_eq_left h, ite_eq_left h']
      exact le_exp_mul_of_log_sub_le (hm _ (mem_image_of_mem a hy)) hp (hw y hy)
    rw [ite_eq_right h]
    exact mul_nonneg (exp_pos _).le (ite_nonneg hp.le le_rfl)
  have hc₁ : firstCrossing hm' hc' hθ u v ≤ exp (δ / θ) * t := by
    refine (firstCrossing_le_iff hm' hc' hθ _ _ _).mpr
      ⟨mul_pos (exp_pos _) ht.1, ht.2.trans ?_⟩
    rw [mul_rpow (exp_pos _).le ht.1.le, ← exp_mul, div_mul_cancel₀ _ hθ.ne', mul_left_comm,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmass (rpow_nonneg ht.1.le _)
  have hg := log_le_log (firstCrossing_pos hm' hc' hθ u v) hc₁
  rw [log_mul (exp_pos _).ne' ht.1.ne', log_exp] at hg
  exact sub_le_iff_le_add.mpr hg

theorem band_uniform_crossing (hi : i ∈ s) (ha : Set.InjOn a s) (ha' : Set.InjOn a' s)
    (h0 : a i = 0) (h0' : a' i = 0) (hside : ∀ y ∈ s, y ≠ i → (0 < a y ↔ 0 < a' y))
    (hm : ∀ y ∈ s.image a, 0 < m y) (hm' : ∀ y ∈ s.image a', 0 < m' y)
    (hw : ∀ y ∈ s, |log (m (a y)) - log (m' (a' y))| ≤ δ)
    (hd : ∀ y ∈ s, y ≠ i → |log |a y| - log (|a' y|)| ≤ δ / θ)
    (hθ : 0 < θ) (u : Bias) (v : ℝ) :
    |log (firstCrossing hm (mem_image.mpr ⟨i, hi, h0⟩) hθ u v) -
      log (firstCrossing hm' (mem_image.mpr ⟨i, hi, h0'⟩) hθ u v)| ≤ δ / θ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact band_uniform_crossing_one hi ha' ha h0' h0 (fun y hy h => (hside y hy h).symm)
      hm' hm (fun y hy => (abs_sub_le_iff.mp (hw y hy)).2)
      (fun y hy h => (abs_sub_le_iff.mp (hd y hy h)).1) hθ u v
  · exact band_uniform_crossing_one hi ha ha' h0 h0' hside hm hm'
      (fun y hy => (abs_sub_le_iff.mp (hw y hy)).1)
      (fun y hy h => (abs_sub_le_iff.mp (hd y hy h)).2) hθ u v

end RemovableSingularityLean.Weights
