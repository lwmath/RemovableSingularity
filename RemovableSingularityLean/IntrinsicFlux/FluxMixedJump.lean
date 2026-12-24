/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxJumpTrace
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing the mixed interface term

§5. Apply Young directly to the mixed jump term on
the actual disjoint arcs. This gives an arbitrary small coefficient
on the jump mass before using any estimate on the curvature trace.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory

private theorem flux_point_young {C ε f s a j : ℝ} (hε : 0 < ε) (hs : 0 < s) (hj : 0 ≤ j) :
    C * (f ^ 2 * a * j) ≤ C ^ 2 / (4 * ε) * (f ^ 2 * s * a ^ 2 * j) +
      ε * (f ^ 2 / s * j) := by
  have h := mul_nonneg (mul_nonneg (sq_nonneg f) hj) (sq_nonneg (C * a * s - 2 * ε))
  field_simp
  linarith only [h]

theorem flux_arc_young {S : Set E3} {s f : E3 → ℝ} {γ : ℝ → E3} {I : Set ℝ}
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hI : MeasurableSet I)
    (hf : ContinuousOn (f ∘ γ) I) (hs : ContinuousOn (s ∘ γ) I)
    (hp : ∀ t ∈ I, 0 < s (γ t))
    (hm : Measurable (I.domRestrict (fun t => Metric.diam (fluxIncoming S s (γ t))))) :
    E C * (∫⁻ t in I, fluxWeightedDensity S s (fun x => f x ^ 2 * gapBaseCurvature S x) γ t) ≤
      E (C ^ 2 / (4 * ε)) * (∫⁻ t in I, fluxArcDensity S s f γ t) +
      E ε * ∫⁻ t in I, fluxWeightedDensity S s (fun x => f x ^ 2 / s x) γ t := by
  unfold fluxWeightedDensity fluxArcDensity
  refine higher_lintegral_split hI hC (by positivity) hε.le ?_ (fun t ht =>
    flux_point_young hε (hp t ht) (mul_nonneg Metric.diam_nonneg (norm_nonneg _)))
  apply aemeasurable_restrict_of_measurable_subtype hI
  have h₁ := (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have h₂ := (continuousOn_iff_continuous_domRestrict.mp hs).measurable
  exact ((h₁.pow_const 2).div h₂).mul (hm.mul ((measurable_deriv γ).norm.comp measurable_subtype_coe))

theorem flux_mixed_jump {S Z : Set E3} {s f : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {C ε : ℝ} (h : FluxJumpTrace S Z s f A T)
    (hf : ContinuousOn f S) (hp : ∀ x ∈ S, f x ≠ 0 → 0 < s x) (hC : 0 ≤ C) (hε : 0 < ε) :
    E C * fluxTraceSum Z A T (fun x => f x ^ 2 * gapBaseCurvature S x) ≤
      E (C ^ 2 / (4 * ε)) * (∑' p : Z, fluxAngularTrace S s f (fun q => (A p q).1) (T p)) +
      E ε * fluxTraceSum Z A T (fun x => f x ^ 2 / s x) := by
  obtain ⟨hw,_,hv,hm,ha⟩ := h
  obtain ⟨N,γ,I,hg⟩ := hw.1
  rw [← hv.2 hg,← ha.2 hg,← hw.2 hg,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left,← tsum_add]
  apply tsum_le_tsum
  intro i
  have hx (t) (ht : t ∈ I i) :
      γ i t ∈ {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0} :=
    by rw [← hg.1]; exact mem_iUnion.mpr ⟨i,t,ht,rfl⟩
  obtain ⟨hi,_,_,hd⟩ := hg.2.2 i
  have hc : ContinuousOn (γ i) (I i) := fun t ht => (hd t ht).1.continuousAt.continuousWithinAt
  exact flux_arc_young hC hε hi (hf.comp hc fun _ ht => (hx _ ht).1.1)
    (fun t ht => (hd t ht).2.2.1.continuousAt.continuousWithinAt)
    (fun t ht => hp _ (hx t ht).1.1 (hx t ht).2.2) (hm hg i)

end RemovableSingularityLean.IntrinsicFlux
