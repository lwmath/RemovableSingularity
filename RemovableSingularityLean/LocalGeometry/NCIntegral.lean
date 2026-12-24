/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Compactness.Compact

/-!
# Integration of the second-order remainder

§2. The original normal is selected measurably. Uniform
bounds on all normal directions follow from a joint limit on the
compact product, without continuity of the selection.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric

open MeasureTheory
open scoped ENNReal

local notation "P" => E3 × E3

variable {S : Set E3} {ν : E3 → E3} {μ : Measure E3} {K : Set P}

/-- Integrability along a measurable selection inside a compact set. -/
theorem nc_integrable (hm : MeasurableSet S) (hμ : μ S < ∞) (hν : Measurable ν)
    (hn : ∀ x ∈ S, (x,ν x) ∈ K) (hk : IsCompact K)
    {f : P → ℝ} (hf : ContinuousOn f K) :
    IntegrableOn (fun x => f (x,ν x)) S μ := by
  classical
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hf
  have ha := (hf.measurable_piecewise (g := fun _ => 0) continuousOn_const
    hk.measurableSet).comp (measurable_id.prodMk hν)
  refine IntegrableOn.of_bound hμ (ha.aestronglyMeasurable.congr ?_) M ?_
  · filter_upwards [ae_restrict_mem hm] with x hx
    exact piecewise_eq_of_mem _ _ _ (hn _ hx)
  · filter_upwards [ae_restrict_mem hm] with x hx
    exact hM _ (hn _ hx)

/-- A joint punctured limit controls the integral over the original surface. -/
theorem nc_integral_limit (hm : MeasurableSet S) (hμ : μ S < ∞)
    (hn : ∀ x ∈ S, (x,ν x) ∈ K) (hk : IsCompact K)
    {R : ℝ → P → ℝ} {F : P → ℝ}
    (hi : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IntegrableOn (fun x => R t (x,ν x)) S μ)
    (hc : ContinuousOn F K)
    (hl : ∀ p ∈ K, Tendsto (Function.uncurry R) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 p) (𝓝 (F p))) :
    Tendsto (fun t => ∫ x in S, R t (x,ν x) ∂μ) (𝓝[≠] 0) (𝓝 (∫ x in S, F (x,ν x) ∂μ)) := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  have h : ∀ᶠ u in (𝓝[≠] (0 : ℝ)) ×ˢ 𝓝ˢ K, ‖R u.1 u.2‖ < M + 1 := by
    rw [hk.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    exact fun p hp => (hl p hp).norm.eventually (gt_mem_nhds
      ((hM p hp).trans_lt (lt_add_one M)))
  refine tendsto_integral_filter_of_norm_le_const
    (hi.mono fun _ ht => ht.aestronglyMeasurable) ⟨M + 1,?_⟩ ?_
  · filter_upwards [h.curry] with t ht
    filter_upwards [ae_restrict_mem hm] with x hx
    exact (ht.self_of_nhdsSet _ (hn x hx)).le
  · filter_upwards [ae_restrict_mem hm] with x hx
    exact (hl _ (hn x hx)).comp (tendsto_id.prodMk tendsto_const_nhds)

end RemovableSingularityLean.LocalGeometry
