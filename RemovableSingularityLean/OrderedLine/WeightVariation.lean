/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightOperator
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Tactic.Linarith

/-!
# From the manuscript's variation hypothesis to the two estimates

The kernel assumption in the Appendix bounds the sum of the supremum
and the total variation. The two operator estimates use separate
bounds on the kernel and the integral of the absolute derivative.
We derive both from the single stated assumption. For the variation
bound we differentiate the two monotone functions obtained by adding
and subtracting the kernel from its accumulated variation.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}

open scoped ENNReal

theorem integral_norm_deriv_le_variation (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hJ : 0 ≤ J)
    (hv : BoundedVariationOn k Set.univ) :
    (∫ t, ‖deriv k t‖) ≤ (eVariationOn k Set.univ).toReal := by
  let a := L - J
  let b := L + J
  have hab : a ≤ b := by unfold a b; linarith only [hJ]
  let V := variationOnFromTo k Set.univ a
  have hm : Monotone V := monotoneOn_univ.mp
    (variationOnFromTo.monotoneOn hv.locallyBoundedVariationOn (Set.mem_univ _))
  have hp : Monotone (V + k) := monotoneOn_univ.mp
    (variationOnFromTo.add_self_monotoneOn hv.locallyBoundedVariationOn (Set.mem_univ _))
  have hn : Monotone (V - k) := monotoneOn_univ.mp
    (variationOnFromTo.sub_self_monotoneOn hv.locallyBoundedVariationOn (Set.mem_univ _))
  have he : (fun t => ‖deriv k t‖) ≤ᵐ[volume] deriv V := by
    filter_upwards [hm.ae_differentiableAt] with t ht
    have hd := hk.differentiable one_ne_zero t
    have hl := hp.deriv_nonneg (x := t)
    have hu := hn.deriv_nonneg (x := t)
    rw [deriv_add ht hd] at hl
    rw [deriv_sub ht hd] at hu
    change ‖deriv k t‖ ≤ deriv V t
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hz : ∀ t ∉ Set.Icc a b, ‖deriv k t‖ = 0 := by
    intro t ht
    exact norm_eq_zero.mpr (by
      by_contra h
      exact ht ((closure_minimal hs isClosed_Icc) (support_deriv_subset h)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have hi := hm.monotoneOn (Set.uIcc a b)
  refine (intervalIntegral.integral_mono_ae hab
    ((hk.continuous_deriv le_rfl).norm.intervalIntegrable _ _)
    hi.intervalIntegrable_deriv he).trans ?_
  have hh := hi.intervalIntegral_deriv_mem_uIcc
  rw [Set.uIcc_of_le (sub_nonneg.mpr (hm hab))] at hh
  refine hh.2.trans ?_
  unfold V
  rw [variationOnFromTo.self, sub_zero]
  exact (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hv)

variable {C₀ C₁ c θmin : ℝ}

/-- The nonnegative extended formulation of the single kernel bound
does not allow infinite variation. -/
theorem kernel_bounds_of_sup_add_variation (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hJ : 0 ≤ J)
    (hp : ∀ t, 0 ≤ k t) (hone : ∫ t, k t = 1)
    (hv : ENNReal.ofReal (sSup (Set.range k)) + eVariationOn k Set.univ ≤
      ENNReal.ofReal (C₀ / J)) :
    (∀ t, k t ≤ C₀ / J) ∧ (∫ t, ‖deriv k t‖) ≤ C₀ / J := by
  have hb := kernel_bddAbove hk.continuous (.of_support_subset_isCompact isCompact_Icc hs)
  have he (t : ℝ) : k t ≤ sSup (Set.range k) := le_csSup hb (Set.mem_range_self t)
  have hpos : 0 < sSup (Set.range k) := by
    by_contra! h
    have hz (t : ℝ) : k t = 0 := le_antisymm ((he t).trans h) (hp t)
    simp only [hz, integral_zero] at hone
    exact zero_ne_one hone
  have hs' := ENNReal.ofReal_le_ofReal_iff'.mp ((le_add_of_nonneg_right
    (bot_le : 0 ≤ eVariationOn k Set.univ)).trans hv)
  have hK := hs'.resolve_right hpos.not_ge
  have hvar : eVariationOn k Set.univ ≤ ENNReal.ofReal (C₀ / J) :=
    (le_add_of_nonneg_left bot_le).trans hv
  have hvar' : BoundedVariationOn k Set.univ :=
    (lt_of_le_of_lt hvar ENNReal.ofReal_lt_top).ne
  refine ⟨fun t => (he t).trans hK, (integral_norm_deriv_le_variation hk hs hJ hvar').trans ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq
    (ENNReal.toReal_ofReal (hpos.le.trans hK))

/-- Both estimates of `l:main` on a finite support, with a common
crossing weight. The matrix norm is written as an inequality for
every input. The mixed estimate uses an ordinary measurable field
in the bias parameter. -/
theorem weighted_line_estimates
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hT : 0 < T)
    (hmin : 0 < θmin) (hlo : θmin ≤ θ) (hθ' : θ ≤ 1) (hJ : 1 ≤ J)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1)
    (hv : ENNReal.ofReal (sSup (Set.range k)) + eVariationOn k Set.univ ≤
      ENNReal.ofReal (C₀ / J))
    (Y : Bias → ℝ → ℝ → E) (hYm : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → Measurable (fun u => Y u x y))
    (hY : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) → ∀ u,
      ‖Y u x y - Y u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)|)
    (hc : 0 < c) (hc' : c ≤ 1 / 6) :
    let W := atomWeight hm (hmin.trans_le hlo) hT hk.continuous hs c
    (∀ Z : ℝ → E,
      √(∑ x ∈ s, m x * W x * ‖Z x - c • interiorAverage s m k θ T Z x‖ ^ 2) ≤
        (1 + 4 * (C₀ / J) * c + (8 + √(interiorColumnConstant C₀ J θmin)) * c ^ 2) *
          √(∑ x ∈ s, m x * W x * ‖Z x‖ ^ 2)) ∧
    (∀ Z : ℝ → E, (∀ z ∈ s, ‖Z z‖ ≤ 1) →
      √(∑ x ∈ s, m x * W x * edgeAverage s m k θ T Y Z x ^ 2) ≤
        (edgeNormConstant C₀ (max C₁ 0) θmin * J ^ (-(1 / 3 : ℝ)) +
          edgeWeightConstant J θmin * c) * √(∑ x ∈ s, m x * W x)) := by
  intro W
  have hj := zero_le_one.trans hJ
  have hθ := hmin.trans_le hlo
  have hc₂ : c ≤ 1 / 2 := by linarith only [hc']
  obtain ⟨hK, hder⟩ := kernel_bounds_of_sup_add_variation hk hs hj hp hone hv
  constructor
  · exact norm_sub_smul_interiorAverage_weighted hm hne hθ hθ' hT hs hp hone hj hc.le hc₂
      hmin hlo hK hk hder
  · intro Z hZ
    refine norm_edgeAverage_weighted hm hne hθ hθ' hT hs hp hone hc.le hc₂ hmin hlo Y hY
      (fun x hx y hy h => (hYm x hx y hy h).stronglyMeasurable)
      hk hK hder hJ (le_max_right C₁ 0) ?_ hZ
    intro x hx y hy z hz h u
    exact (hLip x hx y hy z hz h u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

end RemovableSingularityLean.OrderedLine
