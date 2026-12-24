/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometry of two simultaneous entries

The two coordinates are masses measured outwards from half the
central mass. At a tie their initial values sum to the entire mass
strictly preceding the two entering atoms.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

variable {a b z : ℝ} {u : Bias}

/-- The first coordinate counts mass on the positive side. -/
@[expose] noncomputable def plusStart (s : Finset ℝ) (m : ℝ → ℝ) (x a : ℝ) : ℝ :=
  m x / 2 + ∑ z ∈ s with x < z ∧ z < a, m z

/-- The second coordinate counts mass on the negative side. -/
@[expose] noncomputable def minusStart (s : Finset ℝ) (m : ℝ → ℝ) (x b : ℝ) : ℝ :=
  m x / 2 + ∑ z ∈ s with b < z ∧ z < x, m z

/-- All pairs whose right and left entry times coincide at an interior
bias and strictly before the finite cutoff. -/
@[expose] noncomputable def switchPairs (s : Finset ℝ) (x T : ℝ) : Finset (ℝ × ℝ) :=
  (s ×ˢ s).filter fun p => x < p.1 ∧ p.2 < x ∧
    (x - p.2) / (p.1 - p.2) ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∧ p.1 - p.2 < T

theorem entryTime_lt_iff (x y : ℝ) (u : Bias) (ht : 0 < t) :
    entryTime x y u < t ↔ x - (u : ℝ) * t < y ∧ y < x + (1 - (u : ℝ)) * t := by
  rw [entryTime]
  split
  next h =>
    rw [div_lt_iff₀' (sub_pos.mpr (bias_lt_one u)),
      and_iff_right ((sub_lt_self _ (mul_pos (bias_pos u) ht)).trans h)]
    exact sub_lt_iff_lt_add'
  next h =>
    rw [div_lt_iff₀' (bias_pos u), and_iff_left
      ((le_of_not_gt h).trans_lt (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (bias_lt_one u)) ht)))]
    exact sub_lt_comm

theorem entryTime_switch (ha : x < a) (hb : b < x)
    (hu : (u : ℝ) = (x - b) / (a - b)) :
    entryTime x a u = a - b ∧ entryTime x b u = a - b := by
  have ht := sub_pos.mpr (hb.trans ha)
  have he := (eq_div_iff ht.ne').mp hu
  rw [entryTime, entryTime, ite_eq_left ha, ite_eq_right hb.not_gt,
    div_eq_iff (sub_pos.mpr (bias_lt_one u)).ne', div_eq_iff (bias_pos u).ne']
  exact ⟨by linarith only [he], by linarith only [he]⟩

theorem preceding_switch (s : Finset ℝ) (ha : x < a) (hb : b < x)
    (hu : (u : ℝ) = (x - b) / (a - b)) :
    preceding s x a u = s.filter (fun z => b < z ∧ z < a) ∧
    preceding s x b u = s.filter (fun z => b < z ∧ z < a) := by
  have ht := sub_pos.mpr (hb.trans ha)
  have he := (eq_div_iff ht.ne').mp hu
  obtain ⟨hp, hn⟩ := entryTime_switch ha hb hu
  have he' : x + (1 - (u : ℝ)) * (a - b) = a := by linarith only [he]
  simp only [preceding, hp, hn, entryTime_lt_iff _ _ _ ht, he, he', sub_sub_cancel, and_self]

theorem switch_mass (m : ℝ → ℝ) (hx : x ∈ s) (ha : x < a) (hb : b < x) :
    plusStart s m x a + minusStart s m x b = ∑ z ∈ s with b < z ∧ z < a, m z := by
  have he (z : ℝ) :
      (if b < z ∧ z < a then m z else 0) = (if x = z then m z else 0) +
        (if x < z ∧ z < a then m z else 0) + (if b < z ∧ z < x then m z else 0) := by
    rcases lt_trichotomy z x with h | h | h
    · simp [h, h.ne', h.not_gt, h.trans ha]
    · subst z
      simp [ha, hb]
    · simp [h, h.ne, h.not_gt, hb.trans h]
  rw [sum_filter]
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hx, ← sum_filter, ← sum_filter]
  unfold plusStart minusStart
  ring

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)

include hm hx in
theorem plusStart_pos (a : ℝ) : 0 < plusStart s m x a :=
  add_pos_of_pos_of_nonneg (half_pos (hm x hx))
    (sum_nonneg fun z hz => (hm z (mem_filter.mp hz).1).le)

include hm hx in
theorem minusStart_pos (b : ℝ) : 0 < minusStart s m x b :=
  add_pos_of_pos_of_nonneg (half_pos (hm x hx))
    (sum_nonneg fun z hz => (hm z (mem_filter.mp hz).1).le)

include hm in
theorem plusStart_order (ha : a ∈ s) (hxa : x < a) (haz : a < z) :
    plusStart s m x a + m a ≤ plusStart s m x z := by
  unfold plusStart
  rw [add_assoc, add_comm _ (m a), ← sum_insert
    (show a ∉ s.filter (fun y => x < y ∧ y < a) from fun h =>
      lt_irrefl _ (mem_filter.mp h).2.2)]
  refine add_le_add_right (sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ =>
    (hm y (mem_filter.mp hy).1).le) _
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_filter.mpr ⟨ha, hxa, haz⟩
  · obtain ⟨hy, hxy, hya⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, hxy, hya.trans haz⟩

include hm in
theorem minusStart_order (hb : b ∈ s) (hbx : b < x) (hzb : z < b) :
    minusStart s m x b + m b ≤ minusStart s m x z := by
  unfold minusStart
  rw [add_assoc, add_comm _ (m b), ← sum_insert
    (show b ∉ s.filter (fun y => b < y ∧ y < x) from fun h =>
      lt_irrefl _ (mem_filter.mp h).2.1)]
  refine add_le_add_right (sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ =>
    (hm y (mem_filter.mp hy).1).le) _
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact mem_filter.mpr ⟨hb, hzb, hbx⟩
  · obtain ⟨hy, hby, hyx⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, hzb.trans hby, hyx⟩

end RemovableSingularityLean.OrderedLine
