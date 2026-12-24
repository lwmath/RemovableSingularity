/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.Tactic.Linarith

/-!
# Comparing orders after a translation in bias

For the right-hand entries increase the new bias by `δ`, and for the
left-hand entries decrease it by `δ`. If distances change by at most
`δ` on the logarithmic scale, this delays every observed entry and
advances all the opposite entries. Thus its strict preceding set can
only grow, including at ties.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {ι : Type*} {s : Finset ι} {i j l : ι} {p q : ι → ℝ}
  {δ a b x y x' y' : ℝ} {u v : Bias}

/-- The shift used to delay an atom on the chosen side of `x`. -/
@[expose] def delaysSide (x y δ : ℝ) (u v : Bias) : Prop :=
  if x < y then (v : ℝ) = (u : ℝ) + δ else (u : ℝ) = (v : ℝ) + δ

private theorem log_width_sub_le (hδ : 0 ≤ δ) (ha : a ≤ 1) (hb : 1 / 4 ≤ b)
    (he : a = b + δ) : δ ≤ log a - log b ∧ log a - log b ≤ 4 * δ := by
  have hb' : 0 < b := by linarith only [hb]
  have ha' : 0 < a := by linarith only [hb', he, hδ]
  have h₁ := log_le_sub_one_of_pos (div_pos hb' ha')
  have h₂ := log_le_sub_one_of_pos (div_pos ha' hb')
  rw [log_div hb'.ne' ha'.ne'] at h₁
  rw [log_div ha'.ne' hb'.ne'] at h₂
  have h₃ : b / a ≤ 1 - δ := by
    rw [div_le_iff₀ ha']
    linarith only [he, mul_le_of_le_one_right hδ ha]
  have h₄ : a / b ≤ 1 + 4 * δ := by
    rw [div_le_iff₀ hb']
    linarith only [he, mul_le_mul_of_nonneg_right hb hδ]
  exact ⟨by linarith only [h₁, h₃], by linarith only [h₂, h₄]⟩

theorem delayed_entryTime (hδ : 0 ≤ δ) (hy : y ≠ x) (hy' : y' ≠ x')
    (hside : x < y ↔ x' < y') (hd : |log |y - x| - log (|y' - x'|)| ≤ δ)
    (hs : delaysSide x y δ u v) :
    entryTime x y u ≤ entryTime x' y' v ∧
      |log (entryTime x' y' v) - log (entryTime x y u)| ≤ 5 * δ := by
  rw [← log_le_log_iff (entryTime_pos hy u) (entryTime_pos hy' v), entryTime, entryTime]
  rcases hy.lt_or_gt with h | h
  · have h' := (le_of_not_gt (mt hside.mpr h.not_gt)).lt_of_ne hy'
    rw [delaysSide, ite_eq_right h.not_gt] at hs
    obtain ⟨hl, hh⟩ := log_width_sub_le hδ (bias_lt_one u).le v.property.1 hs
    rw [abs_sub_comm y x, abs_sub_comm y' x', abs_of_pos (sub_pos.mpr h),
      abs_of_pos (sub_pos.mpr h')] at hd
    rw [ite_eq_right h.not_gt, ite_eq_right h'.not_gt,
      log_div (sub_pos.mpr h).ne' (bias_pos u).ne',
      log_div (sub_pos.mpr h').ne' (bias_pos v).ne', abs_le]
    constructor
    · linarith only [hl, (abs_le.mp hd).2]
    · constructor <;> linarith only [hl, hh, (abs_le.mp hd).1, (abs_le.mp hd).2, hδ]
  · have h' := hside.mp h
    rw [delaysSide, ite_eq_left h] at hs
    obtain ⟨hl, hh⟩ := log_width_sub_le hδ (sub_le_self 1 (bias_pos u).le)
      (show 1 / 4 ≤ 1 - (v : ℝ) by linarith only [v.property.2]) (by linarith only [hs])
    rw [abs_of_pos (sub_pos.mpr h), abs_of_pos (sub_pos.mpr h')] at hd
    rw [ite_eq_left h, ite_eq_left h',
      log_div (sub_pos.mpr h).ne' (sub_pos.mpr (bias_lt_one u)).ne',
      log_div (sub_pos.mpr h').ne' (sub_pos.mpr (bias_lt_one v)).ne', abs_le]
    constructor
    · linarith only [hl, (abs_le.mp hd).2]
    · constructor <;> linarith only [hl, hh, (abs_le.mp hd).1, (abs_le.mp hd).2, hδ]

/-- Each label strictly preceding the observed label remains
strictly preceding it after the signed shift. -/
theorem delayed_preceding (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i)
    (hp : Set.InjOn p s) (hq : Set.InjOn q s) (hδ : 0 ≤ δ)
    (ho : ∀ a ∈ s, ∀ b ∈ s, p a < p b ↔ q a < q b)
    (hd : ∀ z ∈ s, z ≠ i → |log |p z - p i| - log (|q z - q i|)| ≤ δ)
    (hs : delaysSide (p i) (p j) δ u v)
    (hl : l ∈ s) (he : entryTime (p i) (p l) u < entryTime (p i) (p j) u) :
    entryTime (q i) (q l) v < entryTime (q i) (q j) v := by
  have hpj : p j ≠ p i := fun h => hne (hp hj hi h)
  have hqj : q j ≠ q i := fun h => hne (hq hj hi h)
  by_cases hn : l = i
  · rw [hn, entryTime_self]
    exact entryTime_pos hqj v
  have hpl : p l ≠ p i := fun h => hn (hp hl hi h)
  have hql : q l ≠ q i := fun h => hn (hq hl hi h)
  have h₁ := (delayed_entryTime hδ hpj hqj (ho i hi j hj) (hd j hj hne) hs).1
  have h₂ (h : delaysSide (q i) (q l) δ v u) :
      entryTime (q i) (q l) v < entryTime (q i) (q j) v := by
    have hh := delayed_entryTime hδ hql hpl (ho i hi l hl).symm
      (by rw [abs_sub_comm]; exact hd l hl hn) h
    exact hh.1.trans_lt (he.trans_le h₁)
  rcases hpj.lt_or_gt with hj' | hj' <;> rcases hpl.lt_or_gt with hl' | hl'
  · have hj'' := (ho j hj i hi).mp hj'
    have hl'' := (ho l hl i hi).mp hl'
    rw [entryTime, entryTime, ite_eq_right hl'.not_gt, ite_eq_right hj'.not_gt,
      div_lt_div_iff_of_pos_right (bias_pos u), sub_lt_sub_iff_left] at he
    rw [entryTime, entryTime, ite_eq_right hl''.not_gt, ite_eq_right hj''.not_gt,
      div_lt_div_iff_of_pos_right (bias_pos v), sub_lt_sub_iff_left]
    exact (ho _ hj _ hl).mp he
  · rw [delaysSide, ite_eq_right hj'.not_gt] at hs
    apply h₂
    rw [delaysSide, ite_eq_left ((ho i hi l hl).mp hl')]
    exact hs
  · rw [delaysSide, ite_eq_left hj'] at hs
    apply h₂
    rw [delaysSide, ite_eq_right ((ho l hl i hi).mp hl').not_gt]
    exact hs
  · have hj'' := (ho i hi j hj).mp hj'
    have hl'' := (ho i hi l hl).mp hl'
    rw [entryTime, entryTime, ite_eq_left hl', ite_eq_left hj',
      div_lt_div_iff_of_pos_right (sub_pos.mpr (bias_lt_one u)), sub_lt_sub_iff_right] at he
    rw [entryTime, entryTime, ite_eq_left hl'', ite_eq_left hj'',
      div_lt_div_iff_of_pos_right (sub_pos.mpr (bias_lt_one v)), sub_lt_sub_iff_right]
    exact (ho _ hl _ hj).mp he

end RemovableSingularityLean.OrderedLine
