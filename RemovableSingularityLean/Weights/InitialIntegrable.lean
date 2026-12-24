/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthAnnulusArea
public import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# Integrable powers above the area growth rate

§6. An intermediate exponent leaves a summable geometric
factor in the dyadic weights. Properness gives finite area on each
closed annulus away from the puncture.
-/

public section

namespace RemovableSingularityLean.Weights

open RemovalCriteria Filter Metric MeasureTheory Real Set

local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

private theorem initial_series {S : Set E3} {s : ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)))
    (h : limsup (dyadicRate (growthArea S)) atTop < s) :
    Summable (dyadicWeight (growthArea S) s) := by
  obtain ⟨t, ht, hts⟩ := exists_between h
  have hz := dyadic_weight_tendsto_zero (growth_area_nonneg S) hb ht
  have hn : (t - s) * log 2 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hts) (log_pos one_lt_two)
  refine (summable_exp_nat_mul_iff.mpr hn).of_norm_bounded_eventually_nat ?_
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have he : dyadicWeight (growthArea S) s j =
      exp (j * ((t - s) * log 2)) * dyadicWeight (growthArea S) t j := by
    unfold dyadicWeight
    rw [← mul_assoc (exp _) (exp _), ← exp_add]
    congr 2
    ring
  rw [Real.norm_of_nonneg (show 0 ≤ dyadicWeight (growthArea S) s j from
    mul_nonneg (exp_pos _).le (growth_area_nonneg S j)), he]
  exact mul_le_of_le_one_right (exp_pos _).le hj.le

private theorem initial_radius (j : ℕ) : growthRadius j = (1 / 2 : ℝ) ^ j := by
  rw [growthRadius, ← mul_neg, exp_nat_mul, exp_neg, exp_log zero_lt_two, one_div]

private theorem initial_area {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (j : ℕ) : μ (S ∩ growthAnnulus (j + 1)) < ⊤ := by
  let r := growthRadius (j + 1)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := by
    rw [show r = _ from initial_radius (j + 1)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
  let K := closedBall (0 : E3) r \ ball 0 (r / 2)
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hu : K ⊆ P₀ := by
    rintro x ⟨hx, hx'⟩
    refine ⟨closedBall_subset_ball hr' hx, ?_⟩
    rintro rfl
    exact hx' (mem_ball_self (half_pos hr))
  have ha : growthAnnulus (j + 1) ⊆ K := fun _ hx =>
    ⟨mem_closedBall_zero_iff.mpr hx.2, fun hy => hx.1.not_ge (mem_ball_zero_iff.mp hy).le⟩
  refine (measure_mono (inter_subset_inter_right S ha)).trans_lt
    (finite_area_of_compact_c1 ?_ (hp.isCompact_inter hk hu) inter_subset_left)
  intro x hx
  obtain ⟨f, hf⟩ := hs x hx
  exact ⟨f, hf.1.of_le (by norm_num), hf.2⟩

theorem initial_integrable {S : Set E3} {s : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)))
    (h : limsup (dyadicRate (growthArea S)) atTop < s) (h₂ : s ≤ 2) :
    IntegrableOn (fun x => ‖x‖ ^ (s - 2))
      (S ∩ {x : E3 | 0 < ‖x‖ ∧ ‖x‖ ≤ 1 / 2}) μ := by
  let A := fun j : ℕ => S ∩ growthAnnulus (j + 1)
  have hsub : S ∩ {x : E3 | 0 < ‖x‖ ∧ ‖x‖ ≤ 1 / 2} ⊆ ⋃ j, A j := by
    rintro x ⟨hx, h₀, h₁⟩
    obtain ⟨_ | j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one h₀ (h₁.trans (by norm_num))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    · exact (h₁.not_gt (by simpa only [zero_add, pow_one] using hj)).elim
    refine mem_iUnion.mpr ⟨j, hx, ?_⟩
    rw [growthAnnulus, initial_radius]
    rw [pow_succ, mul_one_div] at hj
    exact ⟨hj, hj'⟩
  refine IntegrableOn.mono_set (integrableOn_iUnion_of_summable_integral_norm
    (fun j => (growth_annulus_area h₂ S (j + 1) (initial_area hs hp j)).1) ?_) hsub
  have ht := (summable_nat_add_iff 1).2 (initial_series hb h)
  refine (ht.mul_right (((2 : ℝ) ^ (s - 2))⁻¹)).of_norm_bounded fun j => ?_
  have hr : 0 < growthRadius (j + 1) := exp_pos _
  refine (norm_setIntegral_le_of_norm_le_const
    (C := (growthRadius (j + 1) / 2) ^ (s - 2)) (initial_area hs hp j) ?_).trans_eq ?_
  · intro x hx
    rw [norm_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    exact Real.rpow_le_rpow_of_nonpos (half_pos hr) hx.2.1.le (sub_nonpos.mpr h₂)
  · rw [growth_area_eq, Real.div_rpow hr.le zero_le_two, div_eq_mul_inv, mul_right_comm]

end RemovableSingularityLean.Weights
