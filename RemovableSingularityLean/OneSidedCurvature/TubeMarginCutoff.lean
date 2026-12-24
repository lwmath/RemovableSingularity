/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform cutoff for the weighted interior estimates

§4. Truncate an affine function of distance
to the compact set and convolve with a normalized bump of radius one
quarter of the margin. Averaging preserves the Lipschitz constant.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter
open scoped NNReal ContDiff Convolution

local notation "ν" => (Measure.addHaar : Measure E3)

private theorem tube_margin_smooth {f : E3 → ℝ} {C : ℝ≥0}
    (hl : LipschitzWith C f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) (b : ContDiffBump (0 : E3)) :
    let χ := b.normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] f
    ContDiff ℝ 1 χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ (C : ℝ) := by
  intro χ
  have hi (x : E3) : Integrable (fun t => b.normed ν t • f (x - t)) ν :=
    (b.hasCompactSupport_normed (μ := ν)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed hl.continuous.locallyIntegrable x
  refine ⟨b.hasCompactSupport_normed.contDiff_convolution_left _
    b.contDiff_normed hl.continuous.locallyIntegrable,?_,?_⟩
  · intro x
    unfold χ
    rw [convolution_lsmul]
    refine ⟨integral_nonneg (fun t => mul_nonneg (b.nonneg_normed t) (hb _).1),?_⟩
    exact (integral_mono (hi x) b.integrable_normed (fun t =>
      mul_le_of_le_one_right (b.nonneg_normed t) (hb _).2)).trans_eq b.integral_normed
  have hχ : LipschitzWith C χ := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    unfold χ
    rw [convolution_lsmul,convolution_lsmul,← integral_sub (hi x) (hi y)]
    refine (norm_integral_le_of_norm_le
      (b.integrable_normed.mul_const ((C : ℝ) * ‖x - y‖)) ?_).trans ?_
    · filter_upwards with t
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (b.nonneg_normed t)]
      have h := hl.norm_sub_le (x - t) (y - t)
      rw [sub_sub_sub_cancel_right] at h
      exact mul_le_mul_of_nonneg_left h (b.nonneg_normed t)
    rw [integral_mul_const,b.integral_normed,one_mul]
  exact fun _ => norm_fderiv_le_of_lipschitz ℝ hχ

/-- Cut off on a margin of width `r` with derivative bounded by `2 / r`,
independently of the size and geometry of the compact set. -/
theorem tube_margin_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ {K V : Set E3} {r : ℝ},
    IsCompact K → 0 < r → cthickening r K ⊆ V →
    ∃ χ : E3 → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, χ x = 1) ∧
      ∀ x, ‖fderiv ℝ χ x‖ ≤ C / r := by
  refine ⟨2,by norm_num,?_⟩
  intro K V r hk hr hv
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0,contDiff_const,?_,?_,?_,?_,?_⟩
    · exact HasCompactSupport.zero
    · simp
    · simp
    · simp
    · intro x
      rw [fderiv_const_apply,norm_zero]
      positivity
  let C : ℝ≥0 := ⟨2 / r,by positivity⟩
  let f := fun x => max 0 (min (3 / 2 - (C : ℝ) * infDist x K) 1)
  have hl : LipschitzWith C f := by
    apply LipschitzWith.const_max
    apply LipschitzWith.min_const
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := (lipschitz_infDist_pt K).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at h
    rw [Real.dist_eq,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_nonneg C.coe_nonneg,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h C.coe_nonneg
  have hb (x) : f x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  let b : ContDiffBump (0 : E3) := ⟨r / 8,r / 4,by positivity,by linarith⟩
  let χ := b.normed ν ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] f
  obtain ⟨hc,hχ,hd⟩ := tube_margin_smooth hl hb b
  have he (x : E3) (a : ℝ) (ha : ∀ z ∈ ball x (r / 4), f z = a) : χ x = a := by
    have hx := ha x (mem_ball_self b.rOut_pos)
    exact (b.normed_convolution_eq_right (μ := ν)
      (fun z hz => (ha z hz).trans hx.symm)).trans hx
  have hs : tsupport χ ⊆ cthickening r K := by
    apply closure_minimal _ isClosed_cthickening
    intro x hx
    by_contra hn
    have hdist : r ≤ infDist x K := le_of_not_gt fun h =>
      hn (thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt hne).mpr h))
    apply hx
    apply he
    intro z hz
    have h : infDist x K ≤ infDist z K + dist x z := infDist_le_infDist_add_dist
    rw [dist_comm] at h
    have hz' : 3 / 2 ≤ (C : ℝ) * infDist z K := by
      change 3 / 2 ≤ 2 / r * infDist z K
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith [mem_ball.mp hz]
    exact max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr hz'))
  refine ⟨χ,hc,hk.cthickening.of_isClosed_subset (isClosed_tsupport χ) hs,
    hs.trans hv,hχ,?_,hd⟩
  intro x hx
  apply he
  intro z hz
  have hz' : (C : ℝ) * infDist z K ≤ 1 / 2 := by
    change 2 / r * infDist z K ≤ 1 / 2
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    linarith [(infDist_le_dist_of_mem hx).trans (mem_ball.mp hz).le]
  unfold f
  rw [min_eq_right (by linarith : 1 ≤ 3 / 2 - (C : ℝ) * infDist z K),max_eq_right zero_le_one]

end RemovableSingularityLean.OneSidedCurvature
