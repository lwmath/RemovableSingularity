/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Subdivision of a segment of a trajectory

§2. The same number of subintervals works for all intermediate
target times, including negative times and the degenerate segment.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set

theorem exists_flow_subdivision (T : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ n : ℕ, 0 < n ∧ ∀ t ∈ uIcc 0 T, t / n ∈ Ioo (-R) R := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|T| / R)
  have hn' := (div_nonneg (abs_nonneg T) hR.le).trans_lt hn
  refine ⟨n, by exact_mod_cast hn', ?_⟩
  intro t ht
  have ht' : |t| ≤ |T| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc ht
  apply abs_lt.mp
  rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn', mul_comm]
  exact ht'.trans_lt ((div_lt_iff₀ hR).mp hn)

private theorem flow_subdivision_mem {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (t : ℝ) :
    (k : ℝ) * (t / n) ∈ uIcc 0 t := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have he : (n : ℝ) * (t / n) = t := mul_div_cancel₀ _ h.ne'
  rcases le_total 0 t with ht | ht
  · have hd := div_nonneg ht h.le
    exact mem_uIcc.mpr (.inl ⟨mul_nonneg (Nat.cast_nonneg _) hd,
      (mul_le_mul_of_nonneg_right h' hd).trans_eq he⟩)
  · have hd := div_nonpos_of_nonpos_of_nonneg ht h.le
    exact mem_uIcc.mpr (.inr ⟨he.symm.trans_le (mul_le_mul_of_nonpos_right h' hd),
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hd⟩)

theorem flow_iterate_on_segment {F : Type*} {Ψ : ℝ → F → F} {z : ℝ → F}
    {T R : ℝ} {n : ℕ} (hn : 0 < n)
    (hstep : ∀ a ∈ uIcc 0 T, ∀ b ∈ uIcc 0 T, b - a ∈ Ioo (-R) R →
      Ψ (b - a) (z a) = z b)
    {t : ℝ} (ht : t ∈ uIcc 0 T) (hs : t / n ∈ Ioo (-R) R) (k : ℕ) (hk : k ≤ n) :
    (Ψ (t / n))^[k] (z 0) = z (k * (t / n)) ∧ (k : ℝ) * (t / n) ∈ uIcc 0 T := by
  have hmem := uIcc_subset_uIcc_left ht (flow_subdivision_mem hn hk t)
  refine ⟨?_, hmem⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have hm := uIcc_subset_uIcc_left ht (flow_subdivision_mem hn hk' t)
    have he : (k.succ : ℝ) * (t / n) - k * (t / n) = t / n := by
      rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left]
    have h := hstep _ hm _ hmem (he.symm ▸ hs)
    rw [he] at h
    rw [Function.iterate_succ_apply', ih hk' hm]
    exact h

end RemovableSingularityLean.LocalGeometry
