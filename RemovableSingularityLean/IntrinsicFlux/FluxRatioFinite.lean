/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import RemovableSingularityLean.OneSidedCurvature.MassDistances
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.Tactic.NormNum

/-!
# Finite surface integrals of the ratio test

§5. The intrinsic Lipschitz bound gives continuity of the
denominator near the support. Off this compact set the numerator
vanishes locally on the surface. Both integrands are thus continuous
and supported on a surface piece of finite area.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ENNReal

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem flux_ratio_finite {S V : Set E3} {s f : E3 → ℝ}
    (hs : embedded_surface S) (ho : IsOpen V) (hf : ContinuousOn f S)
    (hk : IsCompact (closure {x ∈ S | f x ≠ 0}))
    (hsub : closure {x ∈ S | f x ≠ 0} ⊆ S ∩ V)
    (hp : ∀ x ∈ S ∩ V, 0 < s x)
    (hl : ∀ x ∈ S ∩ V, ∀ y ∈ S ∩ V, edist (s x) (s y) ≤ intrinsicEDist S x y) :
    ContinuousOn (fun x => f x / s x) S ∧
    (∫⁻ x in S, E ((f x / s x)^2) ∂μ) < ⊤ ∧ (∫⁻ x in S, E (f x ^ 2 / s x) ∂μ) < ⊤ := by
  let K := closure {x ∈ S | f x ≠ 0}
  have hks : K ⊆ S := hsub.trans inter_subset_left
  have hz (x) (hx : x ∈ S \ K) : f x = 0 := by
    by_contra h
    exact hx.2 (subset_closure ⟨hx.1,h⟩)
  have hc : ContinuousOn (fun x => f x / s x) S := by
    intro x hx
    by_cases h : x ∈ K
    · have hcont : ContinuousWithinAt s S x := by
        refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
        have hdist := mass_distance_continuous hs x x hx
        have hsmall : intrinsicEDist S x x < ε := (intrinsicEDist_self hx).trans_lt hε
        filter_upwards [self_mem_nhdsWithin,hdist.eventually (gt_mem_nhds hsmall),
          (ho.eventually_mem (hsub h).2).filter_mono nhdsWithin_le_nhds] with y hy hy' hv
        rw [edist_comm]
        exact (hl x (hsub h) y ⟨hy,hv⟩).trans_lt hy'
      exact (hf x hx).div hcont (hp x (hsub h)).ne'
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin,
      (hk.isClosed.isOpen_compl.eventually_mem h).filter_mono nhdsWithin_le_nhds] with y hy hy'
    simp only [hz y ⟨hy,hy'⟩,zero_div]
  have harea : μ K < ⊤ := by
    refine finite_area_of_compact_c1 ?_ hk hks
    intro x hx
    obtain ⟨g,hg⟩ := hs x hx
    exact ⟨g,hg.1.of_le (by norm_num),hg.2⟩
  have hfin (g : E3 → ℝ) (hg : ContinuousOn g S) (hzero : ∀ x ∈ S \ K, g x = 0) :
      (∫⁻ x in S, E (g x) ∂μ) < ⊤ := by
    have hi : IntegrableOn g K μ := (hg.mono hks).integrableOn_of_subset_isCompact
      hk hk.measurableSet Subset.rfl harea.ne
    have hi' : IntegrableOn g S μ := hi.of_forall_sdiff_eq_zero (measurableSet_gap_surface hs) hzero
    exact (lintegral_ofReal_le_lintegral_eNorm g).trans_lt hi'.hasFiniteIntegral
  refine ⟨hc,hfin _ (hc.pow 2) ?_,hfin _ ?_ ?_⟩
  · intro x hx
    simp [hz x hx]
  · have he : (fun x => f x ^ 2 / s x) = fun x => f x * (f x / s x) := by
      funext x
      rw [sq,mul_div_assoc]
    rw [he]
    exact hf.mul hc
  · intro x hx
    simp [hz x hx]

end RemovableSingularityLean.IntrinsicFlux
