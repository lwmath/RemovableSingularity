/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Removing the radial weight in the curvature estimate

§3. On the punctured surface the weights tend to one as
the exponent decreases to zero. Fatou's lemma gives integrability
of the squared curvature on the same window.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory LocalGeometry
open scoped ENNReal

theorem growth_fatou {S : Set E3} {ρ s₀ K : ℝ} (hs : embedded_surface S)
    (hp : proper_in S (ball (0 : E3) 1 \ {0})) (hs₀ : 0 < s₀)
    (h : ∀ s ∈ Ioc 0 s₀, (∫⁻ x in S ∩ ball (0 : E3) ρ,
      ENNReal.ofReal (‖x‖ ^ s * gapBaseCurvature S x ^ 2) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal K) :
    IntegrableOn (fun x => gapBaseCurvature S x ^ 2) (S ∩ ball (0 : E3) ρ)
      (surfaceMeasure E3) := by
  let A := S ∩ ball (0 : E3) ρ
  let μ := (surfaceMeasure E3).restrict A
  let G := fun x => gapBaseCurvature S x ^ 2
  let F := fun (s : ℝ) (x : E3) => ENNReal.ofReal (‖x‖ ^ s * G x)
  have hA : MeasurableSet A := (measurableSet_gap_surface hs).inter measurableSet_ball
  have hn (x) (hx : x ∈ A) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (hp.1 hx.1).2
  have hc : ContinuousOn G A :=
    ((continuousOn_gapBaseCurvature hs).mono inter_subset_left).pow 2
  have hm (s : ℝ) : AEMeasurable (F s) μ := by
    have hw : ContinuousOn (fun x : E3 => ‖x‖ ^ s) A :=
      continuous_norm.continuousOn.rpow_const (fun x hx => .inl (hn x hx))
    exact ((hw.mul hc).aemeasurable hA).ennreal_ofReal
  have hpos : 0 ≤ᵐ[μ] G := Eventually.of_forall fun _ => sq_nonneg _
  refine ⟨hc.aestronglyMeasurable hA,(hasFiniteIntegral_iff_ofReal hpos).mpr ?_⟩
  calc
    (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ≤
        ∫⁻ x, liminf (fun s => F s x) (𝓝[>] (0 : ℝ)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      have hw : Tendsto (fun s : ℝ => ‖x‖ ^ s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa only [Real.rpow_zero] using
          ((Real.continuousAt_const_rpow (b := 0) (hn x hx)).continuousWithinAt
            (s := Ioi (0 : ℝ))).tendsto
      have ht : Tendsto (fun s => F s x) (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (G x))) := by
        have hg := hw.mul_const (G x)
        rw [one_mul] at hg
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg
      exact ht.liminf_eq.ge
    _ ≤ liminf (fun s => ∫⁻ x, F s x ∂μ) (𝓝[>] (0 : ℝ)) := lintegral_liminf_le' hm
    _ ≤ ENNReal.ofReal K := by
      apply liminf_le_of_frequently_le'
      exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hs₀)).mono h).frequently
    _ < ⊤ := ENNReal.ofReal_lt_top

end RemovableSingularityLean.RemovalCriteria
