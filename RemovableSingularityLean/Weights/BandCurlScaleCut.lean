/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherCutoffError
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum

/-!
# Localizing a component on the annulus

§7. Multiply by a smooth weight subordinate to a
single graph neighborhood. The approximations converge pointwise
up to every closed radial endpoint. Their ambient gradients converge
strongly in L² on the full surface.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff ENNReal


local notation "μ" => surfaceMeasure E3

variable {S O : Set E3} {w f : E3 → ℝ} {ψ : ℕ → E3 → ℝ} {L : E3 → E3}

theorem band_curl_scale_bounded {E : Type*} [NormedAddCommGroup E] {g : E3 → E}
    (hs : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hg : Continuous g) (p : ℝ≥0∞) : MemLp g p ((μ).restrict S) := by
  have : IsFiniteMeasure ((μ).restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E3) 1).exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_of_ae_restrict_of_subset hs (ae_restrict_mem measurableSet_closedBall)).mono hC)

theorem band_curl_scale_cut (hs : S ⊆ closedBall (0:E3) 1) (hS : MeasurableSet S)
    (hm : μ S < ⊤) (ho : IsOpen O) (hf : ContDiff ℝ 1 f) (hfo : tsupport f ⊆ O)
    (hw : ContinuousOn w (S ∩ O)) (hψ : ∀ n, ContDiff ℝ 1 (ψ n))
    (ht : TendstoUniformlyOn ψ w atTop (S ∩ O)) (hl : MemLp L 2 ((μ).restrict (S ∩ O)))
    (hd : Tendsto (fun n => eLpNorm (gradient (ψ n) - L) 2
      ((μ).restrict (S ∩ O))) atTop (𝓝 0)) :
    let G := fun z => w z • gradient f z + f z • L z
    MemLp G 2 ((μ).restrict S) ∧
    (∀ y ∈ S, Tendsto (fun n => (ψ n * f) y) atTop (𝓝 (w y * f y))) ∧
    Tendsto (fun n => eLpNorm (gradient (ψ n * f) - G) 2 ((μ).restrict S)) atTop (𝓝 0) := by
  intro G
  have hf' (x) (hx : x ∉ O) : f x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hfo x) hx)
  have hg (x) (hx : x ∉ O) : gradient f x = 0 := by
    have h := notMem_tsupport_iff_eventuallyEq.mp (mt (@hfo x) hx)
    simp [gradient,h.fderiv_eq]
  have hdf : Continuous (gradient f) :=
    (toDual ℝ E3).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hfTop := band_curl_scale_bounded hs hm hf.continuous ∞
  have hg₂ := band_curl_scale_bounded hs hm hdf 2
  have hμ := Measure.restrict_mono_set μ (inter_subset_left (s := S) (t := O))
  have hs' := hS.inter ho.measurableSet
  refine ⟨?_,?_,?_⟩
  · have hwTop : MemLp w ∞ ((μ).restrict (S ∩ O)) := by
      obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one).exists
      obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E3) 1).exists_bound_of_continuousOn
        (hψ n).continuous.continuousOn
      refine memLp_top_of_bound (hw.aestronglyMeasurable hs') (1 + C) ?_
      filter_upwards [ae_restrict_mem hs'] with z hz
      exact (norm_le_norm_sub_add (w z) (ψ n z)).trans (add_le_add
        (by simpa only [dist_eq_norm] using (hn z hz).le) (hC z (hs hz.1)))
    have hG : MemLp G 2 ((μ).restrict (S ∩ O)) :=
      (hwTop.smul (hg₂.mono_measure hμ)).add ((hfTop.mono_measure hμ).smul hl)
    have he : O.indicator G = G := by
      funext x
      by_cases hx : x ∈ O
      · exact indicator_of_mem hx _
      simp [G,hx,hf' x hx,hg x hx]
    have hG' : MemLp (O.indicator G) 2 ((μ).restrict S) := by
      rw [memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet,
        Measure.restrict_restrict ho.measurableSet,inter_comm O]
      exact hG
    rwa [he] at hG'
  · intro y hy
    by_cases h : y ∈ O
    · exact (ht.tendsto_at ⟨hy,h⟩).mul tendsto_const_nhds
    simp [hf' _ h]
  have ht' : Tendsto (fun n => eLpNorm (ψ n - w) ∞ ((μ).restrict (S ∩ O))) atTop (𝓝 0) :=
    higher_error_uniform hs' (fun n => (hψ n).continuous) hw ht
  have h₁ := higher_error_value ho hg hg₂ ht'
  have h₂ := higher_error_derivative ho hf' hfTop hd
  have h := h₁.add h₂
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro n
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2))
  filter_upwards with x
  change gradient (ψ n * f) x - (w x • gradient f x + f x • L x) =
    (ψ n x - w x) • gradient f x + f x • (gradient (ψ n) x - L x)
  rw [gradient,gradient,gradient,fderiv_mul ((hψ n).differentiable one_ne_zero x)
    (hf.differentiable one_ne_zero x),map_add,map_smul,map_smul,sub_smul,smul_sub]
  abel

end RemovableSingularityLean.Weights
