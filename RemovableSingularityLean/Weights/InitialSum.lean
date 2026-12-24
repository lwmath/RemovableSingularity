/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialRing
import Mathlib.Tactic.Linarith

/-!
# Summing inverse moments over the dyadic annuli

§6. Only use enlarged annuli that meet the test region
through their narrow annuli. This localizes the sum to an enlargement
of that region, also when the region consists of the two ends.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal

theorem initial_sum {S A B : Set E3} {α ε C ρ : ℝ} (hm : MeasurableSet S)
    (hB : MeasurableSet B) (ha : α ∈ Icc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1)
    (M : ℝ) (f : E3 → ℝ≥0∞)
    (hA : ∀ x ∈ A, 0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ ‖x‖ ≤ ρ)
    (hwide : ∀ j, (A ∩ growthAnnulus j).Nonempty → initialWide j ⊆ B)
    (h : ∀ j, growthRadius j / 2 ≤ ρ →
      (∫⁻ x in S ∩ growthAnnulus j, f x ∂μ) ≤ E C * μ (S ∩ initialWide j)) :
    (∫⁻ x in S ∩ A, E (initialKernel α ε M x) * f x ∂μ) ≤
      E (exp 10) * E C * E (exp 10) * (4 *
        (∫⁻ x in S ∩ B, E (initialKernel α ε M x) ∂μ)) := by
  let V := fun j => S ∩ (A ∩ growthAnnulus j)
  let W := fun x => E (initialKernel α ε M x)
  let K := E (exp 10) * E C * E (exp 10)
  have hc : S ∩ A ⊆ ⋃ j, V j := by
    intro x hx
    obtain ⟨hn,hu,_⟩ := hA x hx.2
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one hn hu
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine mem_iUnion.mpr ⟨j,hx.1,hx.2,?_⟩
    rw [growthAnnulus, growthRadius, ← mul_neg, exp_nat_mul, exp_neg, exp_log zero_lt_two, ← one_div]
    rw [pow_succ,mul_one_div] at hj
    exact ⟨hj,hj'⟩
  refine (lintegral_mono_set hc).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_right (initial_overlap (S ∩ B) W μ (hm.inter hB)) K)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  by_cases hn : (A ∩ growthAnnulus j).Nonempty
  · have eq : S ∩ B ∩ initialWide j = S ∩ initialWide j := by
      rw [inter_assoc, inter_eq_self_of_subset_right (hwide j hn)]
    obtain ⟨x,hx,hx'⟩ := hn
    rw [eq]
    refine le_trans ?_ (initial_ring hm ha he M f (h j (hx'.1.le.trans (hA x hx).2.2)))
    exact lintegral_mono_set (inter_subset_inter_right _ inter_subset_right)
  · simp only [V, not_nonempty_iff_eq_empty.mp hn, inter_empty, setLIntegral_empty, zero_le]

end RemovableSingularityLean.Weights
