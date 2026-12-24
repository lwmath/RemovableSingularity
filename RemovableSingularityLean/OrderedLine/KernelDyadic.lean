/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.KernelVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summability of the endpoint kernel on dyadic intervals

Appendix. The part of the proof of `l:oned` involving
integration by parts uses the sum of the suprema and the variations on
the closed dyadic intervals. We bound this sum for the actual kernel.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {j : ℤ}

/-- The sum of the variation and the supremum on `D_j`, denoted by `b_j`
in the integration by parts estimate. -/
@[expose] noncomputable def dyadicCost (g : ℝ → E) (j : ℤ) : ℝ :=
  (eVariationOn g (dyadic j)).toReal + sSup ((fun d => ‖g d‖) '' dyadic j)

private theorem dyadic_order {i j : ℤ} {s t : ℝ} (h : i < j)
    (hs : s ∈ dyadic i) (ht : t ∈ dyadic j) : s ≤ t :=
  hs.2.trans ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show i + 1 ≤ j by omega)).trans ht.1)

theorem sum_dyadic_variation_le (g : ℝ → E) (I : Finset ℤ) :
    (∑ j ∈ I, eVariationOn g (dyadic j)) ≤ eVariationOn g Set.univ := by
  refine le_trans ?_
    (eVariationOn.mono g (Set.subset_univ (⋃ j ∈ (I : Set ℤ), dyadic j)))
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert j I h ih =>
    rw [sum_insert (fun hj => (h _ hj).false), coe_insert, Set.biUnion_insert]
    refine le_trans (add_le_add le_rfl ih) (eVariationOn.add_le_union g ?_)
    intro d hd t ht
    obtain ⟨i, hi, ht⟩ := Set.mem_iUnion₂.mp ht
    exact dyadic_order (h i hi) hd ht

private theorem dyadic_norm_sub_le (hv : BoundedVariationOn g Set.univ) {a b : ℝ}
    (ha : a ∈ dyadic j) (hb : b ∈ dyadic j) :
    ‖g a - g b‖ ≤ (eVariationOn g (dyadic j)).toReal := by
  have he := ENNReal.toReal_mono (hv.mono (Set.subset_univ (dyadic j)))
    (eVariationOn.edist_le g ha hb)
  rwa [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at he

theorem dyadicCost_nonneg (hv : BoundedVariationOn g Set.univ) (j : ℤ) :
    0 ≤ dyadicCost g j := by
  have h := (dyadic_endpoints j).1
  have hb : BddAbove ((fun d => ‖g d‖) '' dyadic j) := by
    refine ⟨(eVariationOn g (dyadic j)).toReal + ‖g (2 ^ j)‖, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (dyadic_norm_sub_le hv hd h) _)
  exact add_nonneg ENNReal.toReal_nonneg
    ((norm_nonneg _).trans (le_csSup hb (Set.mem_image_of_mem _ h)))

private noncomputable def halfOpenDyadic (j : ℤ) : Set ℝ :=
  Set.Ico (2 ^ j) (2 ^ (j + 1))

theorem dyadicCost_le (hv : BoundedVariationOn g Set.univ)
    (hi : Integrable (fun d => ‖g d‖ / d)) (j : ℤ) :
    dyadicCost g j ≤ 2 * (eVariationOn g (dyadic j)).toReal +
      2 * ∫ d in Set.Ico (2 ^ j) (2 ^ (j + 1)), ‖g d‖ / d := by
  let V := (eVariationOn g (dyadic j)).toReal
  let r := (2 : ℝ) ^ j
  have hr : 0 < r := dyadic_pos (dyadic_endpoints j).1
  have he : (2 : ℝ) ^ (j + 1) = 2 * r := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  unfold dyadicCost
  rw [← le_sub_iff_add_le']
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (dyadic_endpoints j).1⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  have h : ∫ t in halfOpenDyadic j, ‖g d‖ - V ≤
      ∫ t in halfOpenDyadic j, 2 * r * (‖g t‖ / t) := by
    refine setIntegral_mono_on (integrableOn_const (by
      rw [halfOpenDyadic, Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      ((hi.const_mul _).integrableOn) measurableSet_Ico fun t ht => ?_
    have ht' : t ∈ dyadic j := Set.Ico_subset_Icc_self ht
    have hu := dyadic_norm_sub_le hv hd ht'
    have h₁ : ‖g d‖ - V ≤ ‖g t‖ :=
      sub_le_iff_le_add'.mpr ((norm_le_norm_sub_add _ _).trans (add_le_add_left hu _))
    refine h₁.trans ?_
    have ht₀ := dyadic_pos ht'
    have h₂ := mul_le_mul_of_nonneg_right (ht'.2.trans_eq he)
      (div_nonneg (norm_nonneg (g t)) ht₀.le)
    rwa [mul_div_cancel₀ _ ht₀.ne'] at h₂
  rw [setIntegral_const, halfOpenDyadic, Real.volume_real_Ico, smul_eq_mul, integral_const_mul,
    show (2 : ℝ) ^ (j + 1) - 2 ^ j = r by rw [he]; unfold r; ring, max_eq_left hr.le] at h
  have h' := (mul_le_mul_iff_right₀ hr).mp
    (show r * (‖g d‖ - V) ≤ r * (2 *
      ∫ t in Set.Ico (2 ^ j) (2 ^ (j + 1)), ‖g t‖ / t) from
        by rw [← mul_assoc, mul_comm r 2]; exact h)
  change ‖g d‖ ≤ 2 * V + _ - V
  linarith only [h']

private theorem sum_dyadicCost_le (hv : BoundedVariationOn g Set.univ)
    (hi : Integrable (fun d => ‖g d‖ / d)) (hzero : ∀ d ≤ 0, g d = 0) (I : Finset ℤ) :
    (∑ j ∈ I, dyadicCost g j) ≤ 2 * (eVariationOn g Set.univ).toReal +
      2 * ∫ d, ‖g d‖ / d := by
  have hvar := ENNReal.toReal_mono hv (sum_dyadic_variation_le g I)
  rw [ENNReal.toReal_sum (fun j _ => hv.mono (Set.subset_univ (dyadic j)))] at hvar
  have hdis : (I : Set ℤ).PairwiseDisjoint halfOpenDyadic := by
    have hs (i j : ℤ) (h : i < j) : Disjoint (halfOpenDyadic i) (halfOpenDyadic j) := by
      refine Set.disjoint_left.mpr fun t hi hj => ?_
      exact hi.2.not_ge ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show i + 1 ≤ j by omega)).trans hj.1)
    intro i _ j _ hne
    exact hne.lt_or_gt.elim (hs i j) (fun h => (hs j i h).symm)
  refine (sum_le_sum (s := I) fun j _ => dyadicCost_le hv hi j).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left hvar (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change (∑ j ∈ I, ∫ d in halfOpenDyadic j, ‖g d‖ / d) ≤ _
  rw [← integral_biUnion_finset (s := halfOpenDyadic) I (fun _ _ => measurableSet_Ico)
    hdis (fun _ _ => hi.integrableOn)]
  refine setIntegral_le_integral hi (Filter.Eventually.of_forall fun d => ?_)
  change 0 ≤ ‖g d‖ / d
  rcases le_total d 0 with h | h
  · rw [hzero d h, norm_zero, zero_div]
  · exact div_nonneg (norm_nonneg _) h

theorem summable_dyadicCost (hv : BoundedVariationOn g Set.univ)
    (hi : Integrable (fun d => ‖g d‖ / d)) (hzero : ∀ d ≤ 0, g d = 0) :
    Summable (dyadicCost g) ∧ (∑' j, dyadicCost g j) ≤
      2 * (eVariationOn g Set.univ).toReal + 2 * ∫ d, ‖g d‖ / d := by
  have hn : 0 ≤ dyadicCost g := dyadicCost_nonneg hv
  exact ⟨summable_of_sum_le hn (sum_dyadicCost_le hv hi hzero),
    Real.tsum_le_of_sum_le hn (sum_dyadicCost_le hv hi hzero)⟩

variable [InnerProductSpace ℝ E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {x ξ L J θ θmin C₀ C₁ : ℝ} {u : Bias}

/-- The summability required in `l:oned` holds on the right entries with
a constant independent of all masses, both cutoffs, and the bias. -/
theorem summable_dyadicCost_rightKernel (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)
    (hξ : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x))
    (hu : Set.InjOn (fun z => entryTime x z u) s)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) (hK : ∀ v, k v ≤ C₀ / J)
    (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J) (hJ : 1 ≤ J) (hC : 0 ≤ C₁)
    (hθ : 0 < θmin) (hmin : θmin ≤ θ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1)
    (hLip : ∀ y ∈ s, ∀ z ∈ s, x < y → x < z →
      ‖Y u x y - Y u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)|) :
    let G := rightKernel s m k θ T Y u x ξ
    Summable (dyadicCost G) ∧ (∑' j, dyadicCost G j) ≤
      2 * (3 * C₀ + 2 * C₀ * (1 + C₁ / θmin)) + 2 := by
  intro G
  have hv := eVariationOn_rightKernel_le hm hx hξ hk hs hp hK hder hJ hC hθ hmin T Y hY hLip
  have hV : BoundedVariationOn G Set.univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hC₀ : 0 ≤ C₀ := by
    simpa only [zero_mul] using
      ((le_div_iff₀ (zero_lt_one.trans_le hJ)).mp ((hp 0).trans (hK 0)))
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  obtain ⟨hi, hI⟩ := integral_norm_rightKernel_div_le hm hx hξ hu T hk.continuous
    hs hp hone (hθ.trans_le hmin) Y hY
  have hz : ∀ d ≤ 0, G d = 0 := by
    intro d hd
    refine rightKernel_eq_zero (fun h => ?_) k θ Y
    exact hξ.2.not_ge ((rightRange_lower hm hx h).trans (add_le_of_nonpos_right hd))
  obtain ⟨hsum, hb⟩ := summable_dyadicCost hV hi hz
  exact ⟨hsum, hb.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num))
    (mul_le_of_le_one_right (by norm_num) hI))⟩

end RemovableSingularityLean.OrderedLine
