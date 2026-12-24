/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightVariation
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.MeasureTheory.Measure.Filter

/-!
# Weighted line estimates for completed bias measurability

The appendix. On one conull Borel set all off-diagonal
sections agree with their measurable representatives. Setting all sections
to zero outside this set preserves the same-side bounds and the edge integral.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ}

private theorem exists_measurable_bias_restriction {E : Type*} [Zero E] [MeasurableSpace E]
    (Y : Bias → ℝ → ℝ → E)
    (hYm : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → AEMeasurable (fun u => Y u x y) biasMeasure) :
    ∃ U : Set Bias, (∀ᵐ u ∂biasMeasure, u ∈ U) ∧
      ∀ x ∈ s, ∀ y ∈ s, y ≠ x → Measurable (U.indicator (fun u => Y u x y)) := by
  have hall : ∀ᵐ u ∂biasMeasure, ∀ x y : s, ∀ h : y.val ≠ x.val,
      Y u x y = (hYm x x.property y y.property h).mk (fun v => Y v x y) u := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ae_all_iff.mpr fun h => ?_
    exact (hYm x x.property y y.property h).ae_eq_mk
  obtain ⟨U, hU, hUm, he⟩ := hall.exists_measurable_mem
  refine ⟨U, hU, fun x hx y hy h => ?_⟩
  have heq : Set.EqOn (fun u => Y u x y) ((hYm x hx y hy h).mk (fun u => Y u x y)) U :=
    fun u hu => he u hu ⟨x, hx⟩ ⟨y, hy⟩ h
  rw [Set.indicator_congr heq]
  exact (hYm x hx y hy h).measurable_mk.indicator hUm

variable {m k : ℝ → ℝ} {θ L J C₀ C₁ c θmin : ℝ} {T : WithTop ℝ}

/-- Implementation of both estimates of `l:main` for sections measurable
with respect to the completion of the bias measure. The sums use the
crossing weight directly on the atoms. -/
theorem weighted_line_estimates_of_aemeasurable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hT : 0 < T)
    (hmin : 0 < θmin) (hlo : θmin ≤ θ) (hθ' : θ ≤ 1) (hJ : 1 ≤ J)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1)
    (hv : ENNReal.ofReal (sSup (Set.range k)) + eVariationOn k Set.univ ≤
      ENNReal.ofReal (C₀ / J))
    (Y : Bias → ℝ → ℝ → E)
    (hYm : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → AEMeasurable (fun u => Y u x y) biasMeasure)
    (hY : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) → ∀ u,
      ‖Y u x y - Y u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)|)
    (hc : 0 < c) (hc' : c ≤ 1 / 6) :
    let W := fun x : s => crossingWeight hm x.property (hmin.trans_le hlo) hT hk.continuous hs c
    (∀ Z : ℝ → E,
      √(∑ x : s, m x * W x * ‖Z x - c • interiorAverage s m k θ T Z x‖ ^ 2) ≤
        (1 + 4 * (C₀ / J) * c + (8 + √(interiorColumnConstant C₀ J θmin)) * c ^ 2) *
          √(∑ x : s, m x * W x * ‖Z x‖ ^ 2)) ∧
    (∀ Z : ℝ → E, (∀ z ∈ s, ‖Z z‖ ≤ 1) →
      √(∑ x : s, m x * W x * edgeAverage s m k θ T Y Z x ^ 2) ≤
        (edgeNormConstant C₀ (max C₁ 0) θmin * J ^ (-(1 / 3 : ℝ)) +
          edgeWeightConstant J θmin * c) * √(∑ x : s, m x * W x)) := by
  intro W
  obtain ⟨U, hU, hUm⟩ := exists_measurable_bias_restriction Y hYm
  let Y' := fun u x y => U.indicator (fun v => Y v x y) u
  have hY' : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ u, ‖Y' u x y‖ ≤ 1 :=
    fun x hx y hy h u => (norm_indicator_le_norm_self _ _).trans (hY x hx y hy h u)
  have hLip' : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) → ∀ u,
      ‖Y' u x y - Y' u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)| := by
    intro x hx y hy z hz h u
    have hle := norm_indicator_le_norm_self (s := U) (fun v => Y v x y - Y v x z) u
    rw [Set.indicator_sub] at hle
    exact hle.trans (hLip x hx y hy z hz h u)
  have he (Z : ℝ → E) (x : ℝ) :
      edgeAverage s m k θ T Y Z x = edgeAverage s m k θ T Y' Z x := by
    unfold edgeAverage
    apply integral_congr_ae
    filter_upwards [hU] with u hu
    simp only [Y', Set.indicator_of_mem hu]
  have hW (x : s) : W x = atomWeight hm (hmin.trans_le hlo) hT hk.continuous hs c x :=
    (atomWeight_eq hm (hmin.trans_le hlo) hT hk.continuous hs x.property c).symm
  simpa only [hW, he, ← sum_coe_sort s] using
    weighted_line_estimates hm hne hT hmin hlo hθ' hJ hk hs hp hone hv Y' hUm hY' hLip' hc hc'

end RemovableSingularityLean.OrderedLine
