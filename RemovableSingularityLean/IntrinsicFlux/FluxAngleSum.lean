/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Summing angular integrals by center

Group the angular pieces by their center before summing the integrals.
Only pieces with the same center need to be disjoint. The weight may
be arbitrary since the partition is measurable.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal Real

variable {Z : Set E3} {ι : Type*} [Countable ι] {P : ι → E3} {L : ι → Set ℝ}
    (W : E3 → ℝ → ℝ≥0∞)
    (h : ∀ i, P i ∈ Z ∧ MeasurableSet (L i) ∧ L i ⊆ Ioc (-π) π)
    (hdis : ∀ i j, i ≠ j → P i = P j → Disjoint (L i) (L j))

include h hdis

private theorem flux_angle_sum_partition :
    (∑' i, ∫⁻ θ in L i, W (P i) θ) =
      ∑' p : Z, ∫⁻ θ in ⋃ i ∈ {i | P i = p.val}, L i, W p θ := by
  let g : ι → Z := fun i => ⟨P i, (h i).1⟩
  rw [← tsum_fiberwise (fun i => ∫⁻ θ in L i, W (P i) θ) g]
  refine tsum_congr fun p => ?_
  have hg : g ⁻¹' {p} = {i | P i = p.val} := by
    ext i
    exact Subtype.ext_iff
  have hd : {i | P i = p.val}.PairwiseDisjoint L := by
    intro i hi j hj hij
    exact hdis i j hij (Eq.trans hi (Eq.symm hj))
  rw [hg, lintegral_biUnion (Set.to_countable _) (fun i _ => (h i).2.1) hd]
  refine tsum_congr fun i => ?_
  rw [show P i = p.val from i.property]

theorem flux_angle_sum :
    (∑' i, ∫⁻ θ in L i, W (P i) θ) ≤ ∑' p : Z, ∫⁻ θ in Ioc (-π) π, W p θ := by
  rw [flux_angle_sum_partition W h hdis]
  exact tsum_le_tsum fun _ => lintegral_mono_set (iUnion₂_subset fun i _ => (h i).2.2)

theorem flux_angle_sum_eq
    (ha : ∀ p : Z, ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → W p θ ≠ 0 → ∃ i, P i = p.val ∧ θ ∈ L i) :
    (∑' i, ∫⁻ θ in L i, W (P i) θ) = ∑' p : Z, ∫⁻ θ in Ioc (-π) π, W p θ := by
  rw [flux_angle_sum_partition W h hdis]
  refine tsum_congr fun p => ?_
  let B := ⋃ i ∈ {i | P i = p.val}, L i
  have hm : MeasurableSet B := MeasurableSet.biUnion (Set.to_countable _) fun i _ => (h i).2.1
  have hB : B ⊆ Ioc (-π) π := iUnion₂_subset fun i _ => (h i).2.2
  rw [← lintegral_indicator hm, ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [ha p] with θ hθ
  by_cases hb : θ ∈ B
  · rw [indicator_of_mem hb, indicator_of_mem (hB hb)]
  rw [indicator_of_notMem hb]
  by_cases hin : θ ∈ Ioc (-π) π
  · rw [indicator_of_mem hin]
    by_contra hne
    obtain ⟨i, hi, hiθ⟩ := hθ hin (Ne.symm hne)
    exact hb (mem_iUnion₂.mpr ⟨i, hi, hiθ⟩)
  rw [indicator_of_notMem hin]

end RemovableSingularityLean.IntrinsicFlux
