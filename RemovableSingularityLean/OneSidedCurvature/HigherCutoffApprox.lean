/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.OneSidedCurvature.HigherCutoffError
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Multiplying the local approximants by the partition cutoffs

§4. The ambient product rule is applied only to smooth approximants.
The target derivative is computed from the two limits.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry
open scoped ENNReal ContDiff Topology RealInnerProductSpace

variable {K O S : Set E3} {μ : Measure E3} {ψ : ℕ → E3 → ℝ} {w f : E3 → ℝ} {L : E3 → E3}

theorem higher_cutoff_memLp {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hk : IsCompact K) (hm : μ K < ⊤) (hg : ContinuousOn g K) (p : ℝ≥0∞) :
    MemLp g p (μ.restrict K) := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hg
  exact MemLp.of_bound (hg.aestronglyMeasurable hk.measurableSet) C
    ((ae_restrict_mem hk.measurableSet).mono hC)

private theorem product_gradient (hs : embedded_surface S) {x : E3} (hx : x ∈ S)
    (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w) :
    gapBaseGradient S (w * f) x = w x • gapBaseGradient S f x + f x • gapBaseGradient S w x := by
  obtain ⟨g,hg⟩ := hs x hx
  have ha := hw.differentiable one_ne_zero x
  have hb := hf.differentiable one_ne_zero x
  have h : gradient (w * f) x = w x • gradient f x + f x • gradient w x := by
    rw [gradient, gradient, gradient, fderiv_mul ha hb, map_add, map_smul, map_smul]
  rw [higher_gradient_local hs hx hg (ha.mul hb), higher_gradient_local hs hx hg ha,
    higher_gradient_local hs hx hg hb, h, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, add_smul, smul_sub, smul_sub, smul_smul, smul_smul]
  abel

theorem higher_cutoff_approx (hs : embedded_surface S) (hk : IsCompact K)
    (hks : K ⊆ S) (hm : μ K < ⊤) (ho : IsOpen O) (hf : ContDiff ℝ 1 f)
    (hfo : tsupport f ⊆ O) (hw : ContinuousOn w K)
    (hψ : ∀ n, ContDiff ℝ 1 (ψ n)) (ht : TendstoUniformlyOn ψ w atTop (K ∩ O))
    (hd : Tendsto (fun n => eLpNorm (gapBaseGradient S (ψ n) - L) 2
      (μ.restrict (K ∩ O))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (ψ n * f - w * f) 2 (μ.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (gapBaseGradient S (ψ n * f) -
      (w • gapBaseGradient S f + f • L)) 2 (μ.restrict K)) atTop (𝓝 0) := by
  have ht' := higher_error_uniform (μ := μ) (hk.measurableSet.inter ho.measurableSet)
    (fun n => (hψ n).continuous) (hw.mono inter_subset_left) ht
  have hf' (x) (hx : x ∉ O) : f x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hfo x) hx)
  have hg (x) (hx : x ∉ O) : gapBaseGradient S f x = 0 := by
    have h := notMem_tsupport_iff_eventuallyEq.mp (mt (@hfo x) hx)
    simp [gapBaseGradient, gapTangentialGradient, gradientWithin, h.fderivWithin_eq_of_nhds]
  constructor
  · apply (higher_error_value ho hf' (higher_cutoff_memLp hk hm hf.continuous.continuousOn 2) ht').congr
    intro n
    rw [← sub_mul]
    rfl
  have h₁ := higher_error_value ho hg
    (higher_cutoff_memLp hk hm ((higher_gradient_continuous hs hf).mono hks) 2) ht'
  have h₂ := higher_error_derivative ho hf'
    (higher_cutoff_memLp hk hm hf.continuous.continuousOn ∞) hd
  have h := h₁.add h₂
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro n
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  change gapBaseGradient S (ψ n * f) x - (w x • gapBaseGradient S f x + f x • L x) =
    (ψ n x - w x) • gapBaseGradient S f x + f x • (gapBaseGradient S (ψ n) x - L x)
  rw [product_gradient hs (hks hx) hf (hψ n), sub_smul, smul_sub]
  abel

end RemovableSingularityLean.OneSidedCurvature
