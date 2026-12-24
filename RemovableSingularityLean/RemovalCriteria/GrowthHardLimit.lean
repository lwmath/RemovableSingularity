/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

/-!
# The radial Hardy estimate for Lipschitz tests

§3. The smooth approximations and their tangential gradients
vanish off a common compact surface set. Its finite area gives a single
integrable bound for both terms of the estimate.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Filter Topology MeasureTheory Metric LocalGeometry OneSidedCurvature
open scoped ENNReal ContDiff

local notation "μ" => surfaceMeasure E3

private theorem growth_hard_convergence {ν : Measure E3} {F : ℕ → E3 → ℝ} {f M : E3 → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) ν) (hi : Integrable M ν)
    (hd : ∀ n, ∀ᵐ x ∂ν, ‖F n x‖ ≤ M x)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Integrable f ν ∧ Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) :=
  ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hm ht,
      hasFiniteIntegral_of_dominated_convergence hi.hasFiniteIntegral hd ht⟩,
    tendsto_integral_of_dominated_convergence M hm hi hd ht⟩

theorem growth_hard_limit {S U : Set E3} {C : ℝ} (hs : embedded_surface S)
    (ho : IsOpen U) (hu : S ⊆ U) (hB : U ⊆ ball (0 : E3) 1)
    (h : ∀ v : E3 → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ U →
      (∫ x in S, v x ^ 2 ∂μ) ≤ C * (∫ x in S, ‖x‖ ^ 2 * ‖gapBaseGradient S v x‖ ^ 2 ∂μ))
    (u : E3 → ℝ) (hl : ∃ B, LipschitzOnWith B u S) (hc : HasCompactSupport (S.domRestrict u)) :
    IntegrableOn (fun x => u x ^ 2) S μ ∧
    IntegrableOn (fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S u x‖ ^ 2) S μ ∧
    (∫ x in S, u x ^ 2 ∂μ) ≤ C * (∫ x in S, ‖x‖ ^ 2 * ‖gapBaseGradient S u x‖ ^ 2 ∂μ) := by
  obtain ⟨v,K,B,hk,hks,hv,hz,hbound,hlim⟩ := higher_lip_approx hs ho hu hl hc
  have hm := measurableSet_gap_surface hs
  have harea : μ K < ⊤ := by
    refine finite_area_of_compact_c1 ?_ hk hks
    intro x hx
    obtain ⟨f,hf⟩ := hs x hx
    exact ⟨f,hf.1.of_le (by norm_num),hf.2⟩
  let M := K.indicator (fun _ => B ^ 2)
  have hi : Integrable M ((μ).restrict S) :=
    (integrable_indicator_iff hk.measurableSet).mpr
      (integrableOn_const ((Measure.restrict_le_self K).trans_lt harea).ne)
  have hd (n : ℕ) (x : E3) (hx : x ∈ S) :
      v n x ^ 2 ≤ M x ∧ ‖gapBaseGradient S (v n) x‖ ^ 2 ≤ M x := by
    by_cases hmem : x ∈ K
    · obtain ⟨ha,hg⟩ := hbound n x hx
      rw [show M x = B ^ 2 from indicator_of_mem hmem _]
      exact ⟨sq_le_sq.mpr (ha.trans (le_abs_self _)), pow_le_pow_left₀ (norm_nonneg _) hg 2⟩
    have he : v n =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        (hk.isClosed.isOpen_compl.eventually_mem hmem).filter_mono nhdsWithin_le_nhds] with y hy hyk
      exact hz n y hy hyk
    have hg : gapBaseGradient S (v n) x = 0 := by
      simp only [gapBaseGradient, gapTangentialGradient, gradientWithin, he.fderivWithin_eq_of_mem hx,
        fderivWithin_const_apply, map_zero, inner_zero_right, zero_smul, sub_zero]
    rw [show M x = 0 from indicator_of_notMem hmem _, hg, hz n x hx hmem, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    exact ⟨le_rfl, le_rfl⟩
  have hleft : IntegrableOn (fun x => u x ^ 2) S μ ∧
      Tendsto (fun n => ∫ x in S, v n x ^ 2 ∂μ) atTop (𝓝 (∫ x in S, u x ^ 2 ∂μ)) := by
    refine growth_hard_convergence (F := fun n x => v n x ^ 2) ?_ hi ?_ ?_
    · exact fun n => ((hv n).1.continuous.pow 2).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hd n x hx).1
    filter_upwards [hlim] with x hx using hx.fst_nhds.pow 2
  have hright : IntegrableOn (fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S u x‖ ^ 2) S μ ∧
      Tendsto (fun n => ∫ x in S, ‖x‖ ^ 2 * ‖gapBaseGradient S (v n) x‖ ^ 2 ∂μ) atTop
        (𝓝 (∫ x in S, ‖x‖ ^ 2 * ‖gapBaseGradient S u x‖ ^ 2 ∂μ)) := by
    refine growth_hard_convergence (F := fun n x => ‖x‖ ^ 2 * ‖gapBaseGradient S (v n) x‖ ^ 2)
      ?_ hi ?_ ?_
    · intro n
      exact ((continuous_norm.continuousOn.pow 2).mul
        ((higher_gradient_continuous hs (hv n).1).norm.pow 2)).aestronglyMeasurable hm
    · intro n
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hnorm := (mem_ball_zero_iff.mp (hB (hu hx))).le
      exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)).trans
        (hd n x hx).2
    filter_upwards [hlim] with x hx using (hx.snd_nhds.norm.pow 2).const_mul _
  exact ⟨hleft.1, hright.1, le_of_tendsto_of_tendsto' hleft.2 (hright.2.const_mul C) fun n =>
    h (v n) (hv n).1 (hv n).2.1 (hv n).2.2⟩

end RemovableSingularityLean.RemovalCriteria
