/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutRamp
public import RemovableSingularityLean.OneSidedCurvature.TubeCutScale
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A harmonic cutoff with disjoint transitions

§4. The harmonic drops sum to one. Each distance
belongs to at most one closed transition band. Consequently the
square of the local Lipschitz bound incurs no factor from the
number of annuli.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

private theorem tube_cut_disjoint {t s : ℝ} (ht : 0 < t) {i j : ℕ} (h : i < j)
    (hi : s ∈ Icc (tubeCutScale i * t) (2 * (tubeCutScale i * t)))
    (hj : s ∈ Icc (tubeCutScale j * t) (2 * (tubeCutScale j * t))) : False := by
  have he := mul_le_mul_of_nonneg_right (tube_cut_scale_mono (Nat.succ_le_of_lt h)) ht.le
  rw [(tube_cut_scale i).2.1,mul_assoc] at he
  have hp := mul_pos (zero_lt_two.trans_le (tube_cut_scale i).1) ht
  linarith only [he,hi.2,hj.1,hp]

theorem tube_cut_profile {n : ℕ} {t : ℝ} (hn : 0 < n) (ht : 0 < t) :
    let r := fun j => tubeCutScale j * t
    let a := fun j : ℕ => 1 / ((j : ℝ) + 1) / tubeCutSum n
    let g := fun s => ∑ j ∈ Finset.range n, tubeCutRamp (r j) (a j) s
    (∀ s, g s ∈ Icc 0 1) ∧ (∀ s, s ≤ 2 * t → g s = 1) ∧
    (∀ s, r n ≤ s → g s = 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s u, |g s - g u| ≤ C * |s - u|) ∧
    ∀ s, ∃ C : ℝ, 0 ≤ C ∧ (∀ᶠ u in 𝓝 s, |g u - g s| ≤ C * |u - s|) ∧
      (C = 0 ∨ ∃ j ∈ Finset.range n, s < r (j + 1) ∧ C = a j / r j) := by
  intro r a g
  have hs := tube_cut_sum_pos hn
  have ha (j) : 0 ≤ a j := by unfold a; positivity
  have hr (j) : 0 < r j := mul_pos (zero_lt_two.trans_le (tube_cut_scale j).1) ht
  have hu (j) : 2 * r j < r (j + 1) := by
    unfold r
    rw [(tube_cut_scale j).2.1,mul_assoc]
    linarith only [show 0 < tubeCutScale j * t from hr j]
  have hn' (j) (hj : j ∈ Finset.range n) : r (j + 1) ≤ r n :=
    mul_le_mul_of_nonneg_right (tube_cut_scale_mono (Finset.mem_range.mp hj)) ht.le
  have h (j) := tube_cut_ramp (hr j) (ha j)
  have he : ∑ j ∈ Finset.range n, a j = 1 := by
    unfold a
    rw [← Finset.sum_div]
    exact div_self hs.ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro s
    exact ⟨Finset.sum_nonneg fun j _ => ((h j).1 s).1,
      (Finset.sum_le_sum fun j _ => ((h j).1 s).2).trans_eq he⟩
  · intro s hs'
    exact (Finset.sum_congr rfl fun j _ => (h j).2.1 s
      (hs'.trans (mul_le_mul_of_nonneg_right (tube_cut_scale j).1 ht.le))).trans he
  · intro s hs'
    exact Finset.sum_eq_zero fun j hj => (h j).2.2.1 s
      ((hu j).le.trans ((hn' j hj).trans hs'))
  · refine ⟨∑ j ∈ Finset.range n, a j / r j,
      Finset.sum_nonneg fun j _ => div_nonneg (ha j) (hr j).le,?_⟩
    intro s u
    unfold g
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (h j).2.2.2.1 s u)
  intro s
  have hloc : ∀ᶠ u in 𝓝 s, ∀ j ∈ Finset.range n, s ∉ Icc (r j) (2 * r j) →
      tubeCutRamp (r j) (a j) u = tubeCutRamp (r j) (a j) s := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    by_cases hj : s ∈ Icc (r j) (2 * r j)
    · exact Eventually.of_forall fun _ h' => (h' hj).elim
    exact ((h j).2.2.2.2 s hj).mono fun _ he' _ => he'
  by_cases hmem : ∃ j ∈ Finset.range n, s ∈ Icc (r j) (2 * r j)
  · obtain ⟨j,hj,hj'⟩ := hmem
    refine ⟨a j / r j,div_nonneg (ha j) (hr j).le,?_,
      Or.inr ⟨j,hj,hj'.2.trans_lt (hu j),rfl⟩⟩
    filter_upwards [hloc] with u hu'
    unfold g
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j hj]
    · exact (h j).2.2.2.1 u s
    intro i hi hne
    refine sub_eq_zero.mpr (hu' i hi fun hi' => ?_)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact tube_cut_disjoint ht hlt hi' hj'
    · exact tube_cut_disjoint ht hgt hj' hi'
  · refine ⟨0,le_rfl,?_,Or.inl rfl⟩
    filter_upwards [hloc] with u hu'
    have hgu : g u = g s := Finset.sum_congr rfl fun j hj =>
      hu' j hj (fun h' => hmem ⟨j,hj,h'⟩)
    rw [hgu,sub_self,abs_zero,zero_mul]


end RemovableSingularityLean.OneSidedCurvature
