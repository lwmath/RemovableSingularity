/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Positivity

/-!
# Approximation of Lipschitz tests in coordinates

§2 of `gaplemma`. Extend a compactly supported test by zero and
smooth with normalized bumps. All supports stay inside one compact subset of
the chart. Rademacher and differentiation under the integral identify the
derivatives of the approximants. Lebesgue differentiation gives convergence
of those derivatives for almost every point of the chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff Topology Convolution Pointwise

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {f : E → ℝ} {C : ℝ≥0}

private theorem locallyIntegrable_gap_fderiv (hf : LipschitzWith C f) :
    LocallyIntegrable (fderiv ℝ f) ν := by
  refine (locallyIntegrable_const (C : ℝ)).mono
    (measurable_fderiv ℝ f).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg C.coe_nonneg]
  exact norm_fderiv_le_of_lipschitz ℝ hf

private theorem norm_gap_convolution_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {M : ℝ} (hg : ∀ x, ‖g x‖ ≤ M) (b : ContDiffBump (0 : E)) (x : E) :
    ‖(b.normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] g) x‖ ≤ M := by
  rw [convolution_lsmul]
  refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const M) ?_).trans ?_
  · filter_upwards with t
    rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hg _) (b.nonneg_normed t)
  · rw [integral_mul_const, b.integral_normed, one_mul]

/-- At each fixed center, translation and reflection preserve null sets. -/
private theorem fderiv_gap_convolution (hf : LipschitzWith C f)
    (b : ContDiffBump (0 : E)) (x : E) :
    fderiv ℝ (b.normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] f) x =
      (b.normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] fderiv ℝ f) x := by
  have hint := (b.hasCompactSupport_normed (μ := ν)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed (hf.continuous.locallyIntegrable (μ := ν))
  have hdint := (b.hasCompactSupport_normed (μ := ν)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed (locallyIntegrable_gap_fderiv (ν := ν) hf)
  have hd : ∀ᵐ t ∂ν, DifferentiableAt ℝ f (x - t) :=
    (ν.measurePreserving_sub_left x).quasiMeasurePreserving.tendsto_ae.eventually
      hf.ae_differentiableAt
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun y t => b.normed ν t • f (y - t))
    (F' := fun t => b.normed ν t • fderiv ℝ f (x - t))
    (x₀ := x) (μ := ν) (s := univ) (bound := fun t => b.normed ν t * C)
    univ_mem (fun y _ => (hint y).aestronglyMeasurable) (hint x)
    (hdint x).aestronglyMeasurable
  have hlip : ∀ᵐ t ∂ν, ∀ y ∈ (univ : Set E),
      ‖b.normed ν t • f (y - t) - b.normed ν t • f (x - t)‖ ≤
        b.normed ν t * C * ‖y - x‖ := by
    filter_upwards with t y _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (b.nonneg_normed t), mul_assoc]
    have hsub := hf.norm_sub_le (y - t) (x - t)
    rw [sub_sub_sub_cancel_right] at hsub
    exact mul_le_mul_of_nonneg_left hsub (b.nonneg_normed t)
  have hdiff : ∀ᵐ t ∂ν, HasFDerivAt (fun y => b.normed ν t • f (y - t))
      (b.normed ν t • fderiv ℝ f (x - t)) x := by
    filter_upwards [hd] with t ht
    have H := ht.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const t)
    rw [ContinuousLinearMap.comp_id] at H
    exact H.const_smul (b.normed ν t)
  exact (h hlip (b.integrable_normed.mul_const _) hdiff).2.fderiv

end Smoothing

section Support

variable {E : Type*} [NormedAddCommGroup E] {k s : Set E} {ψ : E → ℝ}

/-- The compact support has a positive margin inside the chart. -/
private theorem lipschitz_gap_zeroExtension {δ : ℝ} (hδ : 0 < δ)
    (hks : cthickening δ k ⊆ s) (hk : IsCompact k)
    (hsupp : Function.support (s.indicator ψ) ⊆ k) {K : ℝ≥0}
    (hlip : LipschitzOnWith K ψ s) :
    ∃ (C : ℝ≥0) (M : ℝ), 0 ≤ M ∧ LipschitzWith C (s.indicator ψ) ∧
      ∀ x, ‖s.indicator ψ x‖ ≤ M := by
  have hsub : k ⊆ s := (self_subset_cthickening k).trans hks
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn (hlip.continuousOn.mono hsub)
  let M := max B 0
  let C := max K (M / δ).toNNReal
  have hM (x : E) : ‖s.indicator ψ x‖ ≤ M := by
    by_cases h : s.indicator ψ x = 0
    · rw [h, norm_zero]
      exact le_max_right _ _
    have hx := hsupp (show x ∈ Function.support (s.indicator ψ) from h)
    rw [Set.indicator_of_mem (hsub hx)]
    exact (hB x hx).trans (le_max_left _ _)
  have hcross (x y : E) (hy : y ∉ s) : dist (s.indicator ψ x) (s.indicator ψ y) ≤
      (C : ℝ) * dist x y := by
    rw [Set.indicator_of_notMem hy, dist_zero_right]
    by_cases h : s.indicator ψ x = 0
    · rw [h, norm_zero]
      exact mul_nonneg C.coe_nonneg dist_nonneg
    have hx := hsupp (show x ∈ Function.support (s.indicator ψ) from h)
    have hd : δ ≤ dist x y := by
      by_contra! hlt
      exact hy (hks (mem_cthickening_of_dist_le y x δ k hx ((dist_comm y x).trans_le hlt.le)))
    have hC : M / δ ≤ (C : ℝ) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
    exact (hM x).trans (((div_le_iff₀ hδ).mp hC).trans (mul_le_mul_of_nonneg_left hd C.coe_nonneg))
  refine ⟨C, M, le_max_right _ _, LipschitzWith.of_dist_le_mul fun x y => ?_, hM⟩
  by_cases hy : y ∈ s
  · by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
      exact (hlip.dist_le_mul x hx y hy).trans <|
        mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg
    · rw [dist_comm, dist_comm x y]
      exact hcross y x hx
  · exact hcross x y hy

private theorem compactSupport_gap_restrict (hk : IsCompact k) (hks : k ⊆ s)
    (hψ : tsupport ψ ⊆ k) : HasCompactSupport (s.domRestrict ψ) := by
  have hk' : IsCompact ((Subtype.val : s → E) ⁻¹' k) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact hk
    · exact fun x hx => ⟨⟨x, hks hx⟩, rfl⟩
  apply HasCompactSupport.of_support_subset_isCompact hk'
  exact fun x hx => hψ (subset_closure (show x.val ∈ Function.support ψ from hx))

end Support

/-- Approximate a compactly supported Lipschitz chart test by C¹ tests supported
in one compact subset of the chart. The bounds are independent of the index,
and the values and differentials converge at almost every chart point. -/
theorem exists_gap_test_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [ν.IsAddHaarMeasure] {s : Set E} {ψ : E → ℝ}
    (hs : IsOpen s) (hμ : μ.restrict s ≪ ν) (hc : HasCompactSupport (s.domRestrict ψ))
    (hlip : ∃ C, LipschitzOnWith C ψ s) :
    ∃ (η : ℕ → E → ℝ) (k : Set E) (C : ℝ≥0) (M : ℝ),
      IsCompact k ∧ k ⊆ s ∧ 0 ≤ M ∧
      (∀ n, HasCompactSupport (s.domRestrict (η n)) ∧ ContDiff ℝ 1 (η n) ∧
        tsupport (η n) ⊆ k ∧ LipschitzWith C (η n) ∧ ∀ x, ‖η n x‖ ≤ M) ∧
      (∀ᵐ x ∂μ.restrict s, Tendsto (fun n => η n x) atTop (𝓝 (ψ x)) ∧
        Tendsto (fun n => fderiv ℝ (η n) x) atTop (𝓝 (fderiv ℝ ψ x))) := by
  let k := Subtype.val '' tsupport (s.domRestrict ψ)
  have hk : IsCompact k := hc.isCompact.image continuous_subtype_val
  have hks : k ⊆ s := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  obtain ⟨δ, hδ, hδs⟩ := hk.exists_cthickening_subset_open hs hks
  let f := s.indicator ψ
  have hsupp : Function.support f ⊆ k := by
    intro x hx
    by_cases h : x ∈ s
    · have hne : ψ x ≠ 0 := by
        simpa only [Function.mem_support, f, Set.indicator_of_mem h] using hx
      exact ⟨⟨x, h⟩, subset_closure (show (⟨x, h⟩ : s) ∈ Function.support
        (s.domRestrict ψ) from hne), rfl⟩
    · exact (hx (Set.indicator_of_notMem h ψ)).elim
  obtain ⟨K, hK⟩ := hlip
  obtain ⟨C, M, hM, hf, hbound⟩ := lipschitz_gap_zeroExtension hδ hδs hk hsupp hK
  let r := fun n : ℕ => min δ (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := lt_min hδ (by positivity)
  let b := fun n : ℕ => (⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩ :
    ContDiffBump (0 : E))
  let η := fun n => (b n).normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] f
  refine ⟨η, cthickening δ k, C, M, hk.cthickening, hδs, hM, ?_, ?_⟩
  · intro n
    have hcη : ContDiff ℝ 1 (η n) :=
      (b n).hasCompactSupport_normed.contDiff_convolution_left _
        (b n).contDiff_normed hf.continuous.locallyIntegrable
    have hsη : tsupport (η n) ⊆ cthickening δ k := by
      apply closure_minimal _ isClosed_cthickening
      intro x hx
      obtain ⟨z, hz, t, ht, rfl⟩ := support_convolution_subset_swap
        (ContinuousLinearMap.lsmul ℝ ℝ) hx
      rw [(b n).support_normed_eq, mem_ball, dist_zero_right] at ht
      apply mem_cthickening_of_dist_le _ z _ _ (hsupp hz)
      rw [dist_eq_norm, add_sub_cancel_left]
      exact ht.le.trans (min_le_left _ _)
    refine ⟨compactSupport_gap_restrict hk.cthickening hδs hsη, hcη, hsη,
      lipschitzWith_of_nnNorm_fderiv_le (hcη.differentiable one_ne_zero) ?_,
      norm_gap_convolution_le hbound (b n)⟩
    intro x
    change ‖fderiv ℝ (η n) x‖ ≤ (C : ℝ)
    unfold η
    rw [fderiv_gap_convolution hf]
    exact norm_gap_convolution_le (fun _ => norm_fderiv_le_of_lipschitz ℝ hf) (b n) x
  · have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
      have hh := (tendsto_const_nhds (x := δ)).min
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [min_eq_right hδ.le] at hh
      exact hh
    have hratio : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
      Eventually.of_forall fun n => by
        change r n ≤ 2 * (r n / 2)
        rw [mul_comm, div_mul_cancel₀ _ two_ne_zero]
    have hd := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hb hratio
      (locallyIntegrable_gap_fderiv (ν := ν) hf)
    filter_upwards [hd.filter_mono hμ.ae_le, ae_restrict_mem hs.measurableSet] with x hdx hx
    have heq : f =ᶠ[𝓝 x] ψ := by
      filter_upwards [hs.mem_nhds hx] with y hy using Set.indicator_of_mem hy ψ
    rw [← heq.eq_of_nhds, ← heq.fderiv_eq]
    refine ⟨ContDiffBump.convolution_tendsto_right_of_continuous hb hf.continuous x, ?_⟩
    exact hdx.congr (fun n =>
      (fderiv_gap_convolution (ν := ν) hf (b n) x).symm)

end RemovableSingularityLean.LocalGeometry
