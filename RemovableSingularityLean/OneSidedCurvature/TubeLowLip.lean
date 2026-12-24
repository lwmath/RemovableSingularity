/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lipschitz cutoffs in the low height estimate

§4. Smooth signed approximants have uniformly bounded values
and tangential gradients on one compact surface set. Its finite area
allows both real integrals to pass to the limit with the same constant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal ContDiff

local notation "μ" => surfaceMeasure E3

variable {S U A : Set E3} {f ζ : E3 → ℝ} {C : ℝ}

private theorem tube_low_gradient_zero {K : Set E3} {x : E3} (hk : IsCompact K)
    (hz : ∀ y ∈ S, y ∉ K → ζ y = 0) (hx : x ∈ S) (hxk : x ∉ K) :
    gapBaseGradient S ζ x = 0 := by
  have he : ζ =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (hk.isClosed.isOpen_compl.eventually_mem hxk).filter_mono nhdsWithin_le_nhds] with y hy hyk
    exact hz y hy hyk
  simp only [gapBaseGradient, gapTangentialGradient, gradientWithin, he.fderivWithin_eq_of_mem hx,
    fderivWithin_const_apply, map_zero, inner_zero_right, zero_smul, sub_zero]

/-- Pass the estimate on a measurable surface subset from smooth ambient
cutoffs to compactly supported relative Lipschitz functions. -/
theorem tube_low_lip (hs : embedded_surface S) (ho : IsOpen U) (hu : S ⊆ U)
    (hA : MeasurableSet A) (ha : A ⊆ S)
    (hfin : ∀ K ⊆ S, IsCompact K → μ K < ⊤)
    (hf : ContinuousOn f S) (hb : ∀ x ∈ S, |f x| ≤ 1)
    (h : ∀ v : E3 → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x in A, v x ^ 2 * f x ^ 2 ∂μ) ≤
        C * ∫ x in A, v x ^ 2 + ‖gapBaseGradient S v x‖ ^ 2 ∂μ)
    (hl : ∃ B, LipschitzOnWith B ζ S) (hc : HasCompactSupport (S.domRestrict ζ)) :
    (∫ x in A, ζ x ^ 2 * f x ^ 2 ∂μ) ≤
      C * ∫ x in A, ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ := by
  obtain ⟨v,K,B,hk,hks,hv,hz,hbound,hlim⟩ := higher_lip_approx hs ho hu hl hc
  have ht := ae_restrict_of_ae_restrict_of_subset ha hlim
  let M := K.indicator (fun _ => B ^ 2 + B ^ 2)
  have hi : Integrable M ((μ).restrict A) :=
    (integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const ((Measure.restrict_le_self K).trans_lt (hfin K hks hk)).ne)
  have hdom (n : ℕ) (x : E3) (hx : x ∈ S) :
      v n x ^ 2 + ‖gapBaseGradient S (v n) x‖ ^ 2 ≤ M x := by
    by_cases hmem : x ∈ K
    · obtain ⟨ha',hg⟩ := hbound n x hx
      rw [show M x = B ^ 2 + B ^ 2 from indicator_of_mem hmem _]
      exact add_le_add (sq_le_sq.mpr (ha'.trans (le_abs_self _)))
        (pow_le_pow_left₀ (norm_nonneg _) hg 2)
    · rw [show M x = 0 from indicator_of_notMem hmem _,
        tube_low_gradient_zero hk (hz n) hx hmem, hz n x hx hmem, norm_zero,
        zero_pow (by decide : 2 ≠ 0), zero_add]
  have hleft : Tendsto (fun n => ∫ x in A, v n x ^ 2 * f x ^ 2 ∂μ) atTop
      (𝓝 (∫ x in A, ζ x ^ 2 * f x ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence M ?_ hi ?_ ?_
    · intro n
      exact (((hv n).1.continuous.continuousOn.pow 2).mul
        ((hf.mono ha).pow 2)).aestronglyMeasurable hA
    · intro n
      filter_upwards [ae_restrict_mem hA] with x hx
      have hsq : f x ^ 2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq.mpr ((hb x (ha hx)).trans (le_abs_self _)))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact (mul_le_of_le_one_right (sq_nonneg _) hsq).trans
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (hdom n x (ha hx)))
    filter_upwards [ht] with x hx
    exact (hx.fst_nhds.pow 2).mul_const _
  have hright : Tendsto (fun n => ∫ x in A,
      v n x ^ 2 + ‖gapBaseGradient S (v n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x in A, ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence M ?_ hi ?_ ?_
    · intro n
      have hg := (higher_gradient_continuous hs (hv n).1).mono ha
      exact (((hv n).1.continuous.continuousOn.pow 2).add
        (hg.norm.pow 2)).aestronglyMeasurable hA
    · intro n
      filter_upwards [ae_restrict_mem hA] with x hx
      rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hdom n x (ha hx)
    filter_upwards [ht] with x hx
    exact (hx.fst_nhds.pow 2).add (hx.snd_nhds.norm.pow 2)
  exact le_of_tendsto_of_tendsto' hleft (hright.const_mul C) fun n =>
    h (v n) (hv n).1 (hv n).2.1 (hv n).2.2

end RemovableSingularityLean.OneSidedCurvature
