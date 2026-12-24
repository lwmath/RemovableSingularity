/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.Crossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric first radius

Appendix. The symmetric first radius is defined on
the entire line. We prove attainment there and Lipschitz continuity
before comparing it to the biased first crossings at atoms.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

/-- Mass in the closed interval of radius `r` around `x`. -/
@[expose] noncomputable def symmetricMass (s : Finset ℝ) (m : ℝ → ℝ) (x r : ℝ) : ℝ :=
  ∑ y ∈ s with |x - y| ≤ r, m y

/-- Symmetric radius `R_x` at threshold `exp (-L)`. -/
@[expose] noncomputable def symmetricRadius (s : Finset ℝ) (m : ℝ → ℝ) (θ L x : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ exp (-L) ≤ symmetricMass s m x r * r ^ θ}

variable (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hθ : 0 < θ)

include hm in
theorem symmetricMass_nonneg (x r : ℝ) : 0 ≤ symmetricMass s m x r :=
  sum_nonneg fun z hz => (hm z (mem_filter.mp hz).1).le

include hm in
theorem symmetricMass_le_of_add_dist_le {a b : ℝ} (h : a + |x - y| ≤ b) :
    symmetricMass s m x a ≤ symmetricMass s m y b := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun z hz _ => (hm z (mem_filter.mp hz).1).le
  intro z hz
  obtain ⟨hz, hx⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz, (abs_sub_le y x z).trans ?_⟩
  rw [abs_sub_comm y x, add_comm]
  exact (add_le_add_left hx _).trans h

include hm hθ in
private theorem isClosed_symmetricCrossing (L x : ℝ) :
    IsClosed {r : ℝ | 0 < r ∧ exp (-L) ≤ symmetricMass s m x r * r ^ θ} := by
  have he : {r : ℝ | 0 < r ∧ exp (-L) ≤ symmetricMass s m x r * r ^ θ} =
      ⋃ a ∈ s.powerset, ({r : ℝ | 0 ≤ r} ∩
        {r | exp (-L) ≤ (∑ z ∈ a, m z) * r ^ θ} ∩ ⋂ z ∈ a, {r | |x - z| ≤ r}) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, mem_powerset]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨s.filter (fun z => |x - z| ≤ r), filter_subset _ _, ⟨hr.le, h⟩,
        fun z hz => (mem_filter.mp hz).2⟩
    · rintro ⟨a, ha, ⟨hr, h⟩, hdist⟩
      have ha' : a ⊆ s.filter (fun z => |x - z| ≤ r) := fun z hz =>
        mem_filter.mpr ⟨ha hz, hdist z hz⟩
      have hsum : ∑ z ∈ a, m z ≤ symmetricMass s m x r :=
        sum_le_sum_of_subset_of_nonneg ha' fun z hz _ => (hm z (mem_filter.mp hz).1).le
      refine ⟨hr.lt_of_ne ?_, h.trans (mul_le_mul_of_nonneg_right hsum (rpow_nonneg hr _))⟩
      intro hz
      rw [← hz, zero_rpow hθ.ne', mul_zero] at h
      exact (exp_pos _).not_ge h
  rw [he]
  refine isClosed_biUnion_finset fun a _ =>
    ((isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const
      (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hθ.le))))).inter ?_
  exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le continuous_const continuous_id

include hm hne hθ in
theorem symmetricRadius_isLeast (L x : ℝ) :
    IsLeast {r : ℝ | 0 < r ∧ exp (-L) ≤ symmetricMass s m x r * r ^ θ}
      (symmetricRadius s m θ L x) := by
  refine (isClosed_symmetricCrossing hm hθ L x).isLeast_csInf ?_ ⟨0, fun r hr => hr.1.le⟩
  obtain ⟨y, hy⟩ := hne
  let a := (exp (-L) / m y) ^ θ⁻¹
  have hp := div_pos (exp_pos (-L)) (hm y hy)
  have ha : 0 < a := rpow_pos_of_pos hp _
  refine ⟨max a |x - y|, ha.trans_le (le_max_left _ _), ?_⟩
  calc
    exp (-L) = m y * a ^ θ := by
      rw [show a = (exp (-L) / m y) ^ θ⁻¹ by rfl, rpow_inv_rpow hp.le hθ.ne',
        mul_div_cancel₀ _ (hm y hy).ne']
    _ ≤ _ := mul_le_mul
      (single_le_sum (fun z hz => (hm z (mem_filter.mp hz).1).le)
        (mem_filter.mpr ⟨hy, le_max_right _ _⟩))
      (rpow_le_rpow ha.le (le_max_left _ _) hθ.le) (rpow_nonneg ha.le _)
      (symmetricMass_nonneg hm _ _)

include hm hne hθ in
theorem symmetricRadius_pos (L x : ℝ) : 0 < symmetricRadius s m θ L x :=
  (symmetricRadius_isLeast hm hne hθ L x).1.1

include hm hne hθ in
theorem symmetricRadius_le_iff (L x r : ℝ) :
    symmetricRadius s m θ L x ≤ r ↔
      0 < r ∧ exp (-L) ≤ symmetricMass s m x r * r ^ θ := by
  have hh := symmetricRadius_isLeast hm hne hθ L x
  refine ⟨fun h => ⟨hh.1.1.trans_le h, hh.1.2.trans ?_⟩, fun h => hh.2 h⟩
  exact mul_le_mul (symmetricMass_le_of_add_dist_le hm (by simpa only [sub_self, abs_zero,
    add_zero] using h)) (rpow_le_rpow hh.1.1.le h hθ.le)
    (rpow_nonneg hh.1.1.le _) (symmetricMass_nonneg hm _ _)

include hm hne hθ in
theorem symmetricRadius_lipschitz (L x y : ℝ) :
    |symmetricRadius s m θ L x - symmetricRadius s m θ L y| ≤ |x - y| := by
  have h (a b : ℝ) : symmetricRadius s m θ L b ≤ symmetricRadius s m θ L a + |a - b| := by
    have hh := (symmetricRadius_isLeast hm hne hθ L a).1
    have hl := le_add_of_nonneg_right (a := symmetricRadius s m θ L a) (abs_nonneg (a - b))
    refine (symmetricRadius_le_iff hm hne hθ _ _ _).mpr ⟨hh.1.trans_le hl, hh.2.trans ?_⟩
    exact mul_le_mul (symmetricMass_le_of_add_dist_le hm le_rfl) (rpow_le_rpow hh.1.le hl hθ.le)
      (rpow_nonneg hh.1.le _) (symmetricMass_nonneg hm _ _)
  have hy := h y x
  rw [abs_sub_comm y x] at hy
  exact abs_sub_le_iff.mpr ⟨by linarith only [hy], by linarith only [h x y]⟩

theorem entryTime_nonneg (x y : ℝ) (u : Bias) : 0 ≤ entryTime x y u := by
  by_cases h : y = x
  · rw [h, entryTime_self]
  exact (entryTime_pos h u).le

theorem abs_sub_le_entryTime (x y : ℝ) (u : Bias) : |x - y| ≤ entryTime x y u := by
  have ht := entryTime_nonneg x y u
  obtain ⟨hl, hr⟩ := (entryTime_le_iff x y u ht).mp le_rfl
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith only [hl, mul_le_mul_of_nonneg_right (bias_lt_one u).le ht]
  · linarith only [hr, mul_nonneg (bias_pos u).le ht]

include hm in
theorem intervalMass_le_symmetricMass (x : ℝ) (u : Bias) (ht : 0 ≤ t) :
    intervalMass s m x u t ≤ symmetricMass s m x t := by
  rw [intervalMass_eq_sum_entries _ _ _ _ ht]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun z hz _ => (hm z (mem_filter.mp hz).1).le
  intro z hz
  obtain ⟨hz, h⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, (abs_sub_le_entryTime x z u).trans h⟩

include hm in
theorem symmetricMass_le_intervalMass (x y : ℝ) (u : Bias) (hr : 0 ≤ r)
    (ht : entryTime x y u + 4 * r ≤ t) :
    symmetricMass s m y r ≤ intervalMass s m x u t := by
  have he := entryTime_nonneg x y u
  obtain ⟨hl, hu⟩ := (entryTime_le_iff x y u he).mp le_rfl
  have hp := mul_le_mul_of_nonneg_left ht (bias_pos u).le
  have hq := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (bias_lt_one u).le)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun z hz _ => (hm z (mem_filter.mp hz).1).le
  intro z hz
  obtain ⟨hz, h⟩ := mem_filter.mp hz
  obtain ⟨ha, hb⟩ := abs_sub_le_iff.mp h
  exact mem_filter.mpr ⟨hz,
    by linarith only [hl, hp, ha, mul_le_mul_of_nonneg_right u.property.1 hr],
    by linarith only [hu, hq, hb, mul_le_mul_of_nonneg_right u.property.2 hr]⟩

variable (hx : x ∈ s)

include hm hx hθ in
theorem symmetricRadius_firstCrossing (L : ℝ) (u : Bias) :
    symmetricRadius s m θ L x ≤ firstCrossing hm hx hθ u L ∧
    firstCrossing hm hx hθ u L ≤ 4 * symmetricRadius s m θ L x := by
  have ha := (firstCrossing_isLeast hm hx hθ u L).1
  have hb := (symmetricRadius_isLeast hm ⟨_, hx⟩ hθ L x).1
  have ht : symmetricRadius s m θ L x ≤ 4 * symmetricRadius s m θ L x :=
    by linarith only [hb.1]
  constructor
  · exact (symmetricRadius_le_iff hm ⟨_, hx⟩ hθ _ _ _).mpr ⟨ha.1, ha.2.trans
      (mul_le_mul_of_nonneg_right (intervalMass_le_symmetricMass hm x u ha.1.le)
        (rpow_nonneg ha.1.le _))⟩
  · refine (firstCrossing_le_iff hm hx hθ _ _ _).mpr ⟨hb.1.trans_le ht, hb.2.trans ?_⟩
    exact mul_le_mul (symmetricMass_le_intervalMass hm x x u hb.1.le
      (by rw [entryTime_self, zero_add])) (rpow_le_rpow hb.1.le ht hθ.le)
      (rpow_nonneg hb.1.le _) ((hm x hx).le.trans
        (mass_le_intervalMass hm hx u (hb.1.le.trans ht)))

end RemovableSingularityLean.OrderedLine
