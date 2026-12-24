/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Continuation along a radial segment

§3, in the construction of the uniform graph. Glue successive local
lifts on closed subintervals. A common positive step suffices, even if
the final local lift is defined beyond the end of the segment.
-/

public section

open Set

namespace RemovableSingularityLean.RemovalCriteria

/-- Continue a constrained path from its initial point to the whole unit
interval whenever every partial path has an extension of fixed length. -/
theorem white_segment {X : Type*} [TopologicalSpace X] {P : ℝ → X → Prop}
    {x : X} {d : ℝ} (hd : 0 < d) (hx : P 0 x)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ γ : ℝ → X, γ 0 = x → ContinuousOn γ (Icc 0 t) →
      (∀ s ∈ Icc 0 t, P s (γ s)) → ∃ φ : ℝ → X, φ t = γ t ∧
        ContinuousOn φ (Icc t (t + d)) ∧ ∀ s ∈ Icc t (t + d), P s (φ s)) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ContinuousOn γ (Icc 0 1) ∧ ∀ s ∈ Icc 0 1, P s (γ s) := by
  have extend (n : ℕ) :
      ∃ γ : ℝ → X, γ 0 = x ∧ ContinuousOn γ (Icc 0 (min (n * d) 1)) ∧
        ∀ s ∈ Icc 0 (min (n * d) 1), P s (γ s) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, min_eq_left zero_le_one]
      refine ⟨fun _ => x, rfl, continuousOn_const, ?_⟩
      intro s hs
      exact (le_antisymm hs.2 hs.1).symm ▸ hx
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      rcases le_total 1 (n * d) with hn | hn
      · rw [min_eq_right (hn.trans (le_add_of_nonneg_right hd.le))]
        rwa [min_eq_right hn] at ih
      rw [min_eq_left hn] at ih
      let t := (n : ℝ) * d
      have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hd.le
      obtain ⟨γ, h0, hγ, hp⟩ := ih
      obtain ⟨φ, he, hφ, hq⟩ := hstep t ⟨ht, hn⟩ γ h0 hγ hp
      let f := fun s => if s ≤ t then γ s else φ s
      have hl : EqOn f γ (Icc 0 t) := fun _ h => ite_eq_left h.2
      have hr : EqOn f φ (Icc t (t + d)) := by
        intro s hs
        by_cases h : s ≤ t
        · rw [le_antisymm h hs.1]
          exact (ite_eq_left le_rfl).trans he.symm
        · exact ite_eq_right h
      have hc := (hγ.congr hl).union_of_isClosed (hφ.congr hr) isClosed_Icc isClosed_Icc
      rw [Icc_union_Icc_eq_Icc ht (le_add_of_nonneg_right hd.le)] at hc
      refine ⟨f, (hl (left_mem_Icc.mpr ht)).trans h0,
        hc.mono (Icc_subset_Icc_right (min_le_left _ _)), ?_⟩
      intro s hs
      by_cases h : s ≤ t
      · rw [hl ⟨hs.1, h⟩]
        exact hp s ⟨hs.1, h⟩
      · have hs' : s ∈ Icc t (t + d) := ⟨le_of_not_ge h, hs.2.trans (min_le_left _ _)⟩
        rw [hr hs']
        exact hq s hs'
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  simpa only [min_eq_right ((div_lt_iff₀ hd).mp hn).le] using extend n

end RemovableSingularityLean.RemovalCriteria
