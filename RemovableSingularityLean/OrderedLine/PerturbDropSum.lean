/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbEdgeProfile
public import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Summing the comparison density over admissions

At a bias where all entry times are distinct, the intervals of
logarithmic level consumed by admissions are disjoint. This gives
the total bound for the comparison density of infinite support.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m g : ℝ → ℝ} {x y z θ T : ℝ} {u : Bias}

/-- The interval of levels consumed by the admission of `y`. -/
@[expose] noncomputable def entryLevels (s : Finset ℝ) (m : ℝ → ℝ)
    (θ x y : ℝ) (u : Bias) : Set ℝ :=
  Set.Ioc (-log (entryMass s m x y u (m y) * entryTime x y u ^ θ))
    (-log (entryMass s m x y u 0 * entryTime x y u ^ θ))

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)

include hm hx in
theorem integral_entryLevels (hy : y ∈ s) (hne : y ≠ x) (hg : Continuous g)
    (hi : Integrable g) (θ : ℝ) (u : Bias) :
    (∫ q in Set.Ioc 0 (m y), entryDensity s m g θ x y u q) =
      ∫ v in entryLevels s m θ x y u, g v := by
  have he : entryMass s m x y u (m y) = entryMass s m x y u 0 + m y := by
    rw [entryMass, entryMass, add_zero]
  have hp := entryMass_pos hm hx hne u le_rfl
  have hd := rpow_pos_of_pos (entryTime_pos hne u) θ
  have hh := neg_le_neg (log_le_log (mul_pos hp hd)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hm y hy).le) hd.le))
  rw [integral_entryDensity_eq_massDrop hm hx hy hne hg hi, massDrop,
    cumulative, ← Set.Iic_union_Ioc_eq_Iic hh, setIntegral_union
      (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
    cumulative, add_sub_cancel_left, entryLevels, he]

include hm hx in
private theorem entryLevels_disjoint (hy : y ∈ s) (hne : y ≠ x)
    (hθ : 0 < θ) (ht : entryTime x y u < entryTime x z u) :
    Disjoint (entryLevels s m θ x y u) (entryLevels s m θ x z u) := by
  have he : entryMass s m x y u (m y) ≤ entryMass s m x z u 0 := by
    rw [entryMass, entryMass, add_zero, add_comm, ← sum_insert
      (show y ∉ preceding s x y u from fun h => (mem_filter.mp h).2.false)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a ha _ => (hm a (mem_filter.mp ha).1).le)
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_filter.mpr ⟨hy, ht⟩
    · obtain ⟨ha, ha'⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha, ha'.trans ht⟩
  have hp := entryMass_pos hm hx hne u (hm y hy).le
  have hd := rpow_pos_of_pos (entryTime_pos hne u) θ
  have hh := neg_le_neg (log_le_log (mul_pos hp hd)
    (mul_le_mul he (rpow_le_rpow (entryTime_pos hne u).le ht.le hθ.le) hd.le (hp.le.trans he)))
  exact Set.Ioc_disjoint_Ioc.mpr ((min_le_right _ _).trans (hh.trans (le_max_left _ _)))

include hm hx in
theorem sum_entryDrop_le {A : Finset ℝ} (hA : A ⊆ s) (hxA : x ∉ A)
    (hg : Continuous g) (hi : Integrable g) (hp : ∀ v, 0 ≤ g v)
    (hθ : 0 < θ) (T : ℝ) (hu : Set.InjOn (fun y => entryTime x y u) A) :
    ∑ y ∈ A, entryDrop s m g θ T x y u ≤ ∫ v, g v := by
  have hd : (A : Set ℝ).PairwiseDisjoint (fun y => entryLevels s m θ x y u) := by
    intro y hy z hz hne
    have hn : entryTime x y u ≠ entryTime x z u := fun h => hne (hu hy hz h)
    rcases hn.lt_or_gt with h | h
    · exact entryLevels_disjoint hm hx (hA hy) (ne_of_mem_of_not_mem (show y ∈ A from hy) hxA) hθ h
    · exact (entryLevels_disjoint hm hx (hA hz) (ne_of_mem_of_not_mem (show z ∈ A from hz) hxA) hθ h).symm
  calc
    _ ≤ ∑ y ∈ A, ∫ v in entryLevels s m θ x y u, g v := by
      refine sum_le_sum fun y hy => ?_
      rw [entryDrop, integral_entryLevels hm hx (hA hy) (ne_of_mem_of_not_mem (show y ∈ A from hy) hxA) hg hi]
      split
      · exact le_rfl
      · exact integral_nonneg hp
    _ ≤ _ := by
      rw [← integral_biUnion_finset A (s := fun y => entryLevels s m θ x y u)
        (fun _ _ => measurableSet_Ioc) hd (fun _ _ => hi.integrableOn)]
      exact setIntegral_le_integral hi (Eventually.of_forall hp)

include hm hx in
theorem integrable_entryDrop (hy : y ∈ s) (hne : y ≠ x) (hg : Continuous g)
    (hi : Integrable g) (hp : ∀ v, 0 ≤ g v) (θ T : ℝ) :
    Integrable (entryDrop s m g θ T x y) biasMeasure := by
  have he : entryDrop s m g θ T x y = fun u : Bias =>
      if entryTime x y u < T then
        massDrop g (entryTime x y u ^ θ) (entryMass s m x y u 0) (m y) else 0 := by
    funext u
    rw [entryDrop, integral_entryDensity_eq_massDrop hm hx hy hne hg hi]
  have hσ : Measurable (fun u : Bias => entryMass s m x y u 0) := by
    simp only [entryMass, preceding, sum_filter, add_zero]
    refine Finset.measurable_fun_sum _ fun z _ => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (continuous_entryTime x z).measurable (continuous_entryTime x y).measurable
  have ht := (continuous_entryTime x y).measurable
  have hk := (continuous_cumulative hi).measurable
  have hd : Measurable (entryDrop s m g θ T x y) := by
    rw [he]
    exact Measurable.ite (measurableSet_lt ht measurable_const)
      ((hk.comp (hσ.mul (ht.pow_const θ)).log.neg).sub
        (hk.comp ((hσ.add measurable_const).mul (ht.pow_const θ)).log.neg)) measurable_const
  refine (integrable_const (∫ v, g v)).mono' hd.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [entryDrop, integral_entryLevels hm hx hy hne hg hi]
  split
  · rw [Real.norm_of_nonneg (integral_nonneg hp)]
    exact setIntegral_le_integral hi (Eventually.of_forall hp)
  · rw [norm_zero]
    exact integral_nonneg hp

end RemovableSingularityLean.OrderedLine
