/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NormNum

/-!
# Local errors in the stability test

§4. Extend each localized error by zero before using the
finite partition. The cutoff and its derivative have the same support bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry
open scoped ENNReal ContDiff Topology

variable {K O : Set E3} {μ : Measure E3} {E : Type*}
  [NormedAddCommGroup E]

theorem higher_error_uniform {ψ : ℕ → E3 → ℝ} {w : E3 → ℝ}
    (hk : MeasurableSet K) (hψ : ∀ n, Continuous (ψ n)) (hw : ContinuousOn w K)
    (ht : TendstoUniformlyOn ψ w atTop K) :
    Tendsto (fun n => eLpNorm (ψ n - w) ∞ (μ.restrict K)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases he : ε = ⊤
  · exact Eventually.of_forall fun _ => he.symm ▸ le_top
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε.toReal
    (ENNReal.toReal_pos hε.ne' he)] with n hn
  have hc : ContinuousOn (ψ n - w) K := (hψ n).continuousOn.sub hw
  rw [eLpNorm_exponent_top (hc.aestronglyMeasurable hk)]
  refine le_trans (eLpNormEssSup_le_of_ae_bound (C := ε.toReal) ?_) (ENNReal.ofReal_toReal_le)
  filter_upwards [ae_restrict_mem hk] with z hz
  simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm] using (hn z hz).le

theorem higher_error_local {u : ℕ → E3 → E} (ho : IsOpen O)
    (hu : ∀ n x, x ∉ O → u n x = 0)
    (ht : Tendsto (fun n => eLpNorm (u n) 2 (μ.restrict (K ∩ O))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n) 2 (μ.restrict K)) atTop (𝓝 0) := by
  apply ht.congr
  intro n
  have h : O.indicator (u n) = u n := by
    ext x
    by_cases hx : x ∈ O
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hu n x hx]
  rw [inter_comm, ← Measure.restrict_restrict ho.measurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet, h]

theorem higher_error_value [NormedSpace ℝ E] {ψ : ℕ → E3 → ℝ} {w : E3 → ℝ} {f : E3 → E}
    (ho : IsOpen O) (hf : ∀ x, x ∉ O → f x = 0) (hm : MemLp f 2 (μ.restrict K))
    (ht : Tendsto (fun n => eLpNorm (ψ n - w) ∞ (μ.restrict (K ∩ O))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((ψ n - w) • f) 2 (μ.restrict K)) atTop (𝓝 0) := by
  apply higher_error_local ho (fun n x hx => by simp [hf x hx])
  have hg := hm.mono_measure (Measure.restrict_mono_set μ (inter_subset_left (s := K) (t := O)))
  have ht' := ENNReal.Tendsto.mul_const ht (Or.inr hg.eLpNorm_ne_top)
  rw [zero_mul] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => zero_le) fun _ => eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num)

theorem higher_error_derivative {u : ℕ → E3 → E3} {f : E3 → ℝ}
    (ho : IsOpen O) (hf : ∀ x, x ∉ O → f x = 0) (hm : MemLp f ∞ (μ.restrict K))
    (ht : Tendsto (fun n => eLpNorm (u n) 2 (μ.restrict (K ∩ O))) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f • u n) 2 (μ.restrict K)) atTop (𝓝 0) := by
  apply higher_error_local ho (fun n x hx => by simp [hf x hx])
  have hg := hm.mono_measure (Measure.restrict_mono_set μ (inter_subset_left (s := K) (t := O)))
  have ht' := ENNReal.Tendsto.const_mul ht (Or.inr hg.eLpNorm_ne_top)
  rw [mul_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => zero_le) fun _ => eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num)

end RemovableSingularityLean.OneSidedCurvature
