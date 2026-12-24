/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLipBase
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import RemovableSingularityLean.LocalGeometry.LogGapApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passage to Lipschitz tests for continuous first-order densities

§2. All approximating jets belong over one compact subset
to a fixed closed ball. The resulting bound is integrable even
when coefficients grow at the boundary of the chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

local notation "Jet" => ℝ × (Plane →L[ℝ] ℝ)
local notation "Domain" => Plane × (ℝ × (Plane →L[ℝ] ℝ))

/-- Transfer a sign inequality and integrability by a common compact bound.
The first conclusion needs no sign assumption. -/
theorem sv_lipschitz_limit {s : Set Plane} (hs : IsOpen s)
    (J : Domain → ℝ) (hc : ContinuousOn J (s ×ˢ univ)) (hz : ∀ x ∈ s, J (x, 0) = 0)
    {u : Plane → ℝ} (hu : HasCompactSupport (s.domRestrict u))
    (hl : ∃ C, LipschitzOnWith C u s) :
    let V := fun (v : Plane → ℝ) x => J (x, v x, D v x)
    IntegrableOn (V u) s ∧
      ((∀ v : Plane → ℝ, ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ s →
        0 ≤ ∫ x in s, V v x) → 0 ≤ ∫ x in s, V u x) := by
  intro V
  obtain ⟨η, k, C, M, hk, hks, -, hη, hlim⟩ :=
    exists_gap_test_approx hs (Measure.restrict_le_self (μ := volume) (s := s)).absolutelyContinuous
      hu hl
  have hm (n) : AEStronglyMeasurable (V (η n)) (volume.restrict s) := by
    have hv := (hη n).2.1
    have hjet : Continuous (fun x => (x, η n x, D (η n) x)) :=
      continuous_id.prodMk (hv.continuous.prodMk (hv.continuous_fderiv one_ne_zero))
    exact (hc.comp hjet.continuousOn (fun _ hx => ⟨hx, mem_univ _⟩)).aestronglyMeasurable
      hs.measurableSet
  have hlim' : ∀ᵐ x ∂volume.restrict s, Tendsto (fun n => V (η n) x) atTop (𝓝 (V u x)) := by
    filter_upwards [hlim, ae_restrict_mem hs.measurableSet] with x hx hxs
    have hj : Tendsto (fun n => (x, η n x, D (η n) x)) atTop (𝓝 (x,u x,D u x)) :=
      tendsto_const_nhds.prodMk_nhds (hx.1.prodMk_nhds hx.2)
    exact (hc.continuousAt (hs.prod isOpen_univ |>.mem_nhds
      (show (x,u x,D u x) ∈ s ×ˢ (univ : Set Jet) from ⟨hxs, mem_univ _⟩))).tendsto.comp hj
  let B := closedBall (0 : Jet) (max M C)
  obtain ⟨K, hK⟩ := (hk.prod (isCompact_closedBall (0 : Jet) (max M C))).exists_bound_of_continuousOn
    (hc.mono (prod_mono hks (subset_univ B)))
  let G := k.indicator (fun _ => K)
  have hG : IntegrableOn G s := ((integrable_indicator_iff hk.measurableSet).mpr
    (integrableOn_const hk.measure_lt_top.ne)).integrableOn
  have hb (n) : ∀ᵐ x ∂volume.restrict s, ‖V (η n) x‖ ≤ G x := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    obtain ⟨-, -, ht, hC, hM⟩ := hη n
    by_cases h : x ∈ k
    · rw [show G x = K from indicator_of_mem h _]
      refine hK (_,_,_) ⟨h, ?_⟩
      rw [mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le_max (hM x) (norm_fderiv_le_of_lipschitz ℝ hC)
    · have hnot : x ∉ tsupport (η n) := fun h' => h (ht h')
      have hzero : η n x = 0 := Function.notMem_support.mp fun hx' =>
        hnot (subset_tsupport (η n) hx')
      have hv : V (η n) x = 0 := by
        unfold V
        rw [hzero, fderiv_of_notMem_tsupport ℝ hnot]
        exact hz x hx
      rw [hv, norm_zero, show G x = 0 from indicator_of_notMem h _]
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hm hlim',
    hasFiniteIntegral_of_dominated_convergence hG.hasFiniteIntegral hb hlim'⟩, fun h => ?_⟩
  apply ge_of_tendsto (tendsto_integral_of_dominated_convergence G hm hG hb hlim')
  refine Eventually.of_forall fun n => h (η n) (hη n).2.1 ?_ ((hη n).2.2.1.trans hks)
  exact hk.of_isClosed_subset (isClosed_tsupport _) (hη n).2.2.1

end RemovableSingularityLean.LocalGeometry
