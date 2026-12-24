/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Compactness.Lindelof

/-!
# Assembling local comparisons of surface measures

§2. On a Borel part of a chart target, pass from
comparisons with the density at each center to equality with the weighted
measure. The disjoint pieces of a countable subcover suffice, even when the
whole surface has infinite measure.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {A : Set E3} {J : E3 → ℝ}

private theorem chart_measure_cover {μ ν : Measure E3} {c : ℝ≥0∞}
    (hloc : ∀ y ∈ A, ∃ U : Set E3, IsOpen U ∧ y ∈ U ∧
      ∀ s : Set E3, MeasurableSet s → s ⊆ A ∩ U → μ s ≤ c * ν s ∧ ν s ≤ c * μ s)
    {s : Set E3} (hs : MeasurableSet s) (hsub : s ⊆ A) :
    μ s ≤ c * ν s ∧ ν s ≤ c * μ s := by
  classical
  rcases A.eq_empty_or_nonempty with h | h
  · have hs' := subset_empty_iff.mp (h ▸ hsub)
    simp [hs']
  have : Nonempty A := h.to_subtype
  choose U ho hy hU using (fun y : A => hloc y y.2)
  obtain ⟨f, hcover⟩ := (HereditarilyLindelofSpace.isLindelof A).indexed_countable_subcover U ho
    (fun y hy' => mem_iUnion.mpr ⟨⟨y, hy'⟩, hy _⟩)
  let t (i : ℕ) := s ∩ U (f i)
  have ht (i : ℕ) : MeasurableSet (t i) := hs.inter (ho _).measurableSet
  have heq : (⋃ i, disjointed t i) = s := by
    rw [iUnion_disjointed]
    change (⋃ i, s ∩ U (f i)) = s
    rw [← inter_iUnion, inter_eq_self_of_subset_left (hsub.trans hcover)]
  have hcomp (i : ℕ) : μ (disjointed t i) ≤ c * ν (disjointed t i) ∧
      ν (disjointed t i) ≤ c * μ (disjointed t i) :=
    hU (f i) _ (MeasurableSet.disjointed ht i)
      ((disjointed_subset t i).trans (inter_subset_inter_left _ hsub))
  rw [← heq, measure_iUnion (disjoint_disjointed t) (MeasurableSet.disjointed ht),
    measure_iUnion (disjoint_disjointed t) (MeasurableSet.disjointed ht),
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum (fun i => (hcomp i).1), tsum_le_tsum (fun i => (hcomp i).2)⟩

private theorem chart_measure_remove_factor {a b : ℝ≥0∞}
    (h : ∀ K : ℝ, 1 < K → a ≤ ENNReal.ofReal K ^ 7 * b) : a ≤ b := by
  have ht : Tendsto (fun K : ℝ => ENNReal.ofReal K ^ 7) (𝓝[>] 1) (𝓝 1) := by
    have h' := ENNReal.tendsto_ofReal
      (show Tendsto (fun K : ℝ => K) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds)
    simpa using ENNReal.Tendsto.pow (n := 7) h'
  have hl := ENNReal.Tendsto.mul_const (b := b) ht (Or.inl one_ne_zero)
  rw [one_mul] at hl
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun K hK => h K hK)

private theorem chart_measure_density {s : Set E3} (hs : MeasurableSet s)
    {y : E3} {K : ℝ} (hK : 0 ≤ K) {a : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal K ^ 6 * (ENNReal.ofReal (J y) * surfaceMeasure E3 s) ∧
      ENNReal.ofReal (J y) * surfaceMeasure E3 s ≤ ENNReal.ofReal K ^ 6 * a)
    (hj : ∀ z ∈ s, J y < K * J z ∧ J z < K * J y) :
    a ≤ ENNReal.ofReal K ^ 7 * (surfaceMeasure E3).withDensity (fun z => ENNReal.ofReal (J z)) s ∧
    (surfaceMeasure E3).withDensity (fun z => ENNReal.ofReal (J z)) s ≤ ENNReal.ofReal K ^ 7 * a := by
  rw [withDensity_apply _ hs]
  rw [← setLIntegral_const] at ha
  constructor
  · rw [pow_succ, mul_assoc]
    refine ha.1.trans (mul_le_mul_right ?_ _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hs (fun z hz => ?_)
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hj z hz).1.le
  · rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_right ha.2 _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hs (fun z hz => ?_)
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hj z hz).2.le

variable {N : Type*} [EMetricSpace N] [MeasurableSpace N] [BorelSpace N]
    {e : OpenPartialHomeomorph N E3}

private theorem chart_measure_map_apply (hA : MeasurableSet A) (htarget : A ⊆ e.target)
    {s : Set E3} (hs : MeasurableSet s) :
    Measure.map e ((surfaceMeasure N).restrict (e.symm '' A)) s =
      surfaceMeasure N (e.symm '' (s ∩ A)) := by
  have hm := hA.image_of_continuousOn_injOn (e.symm.continuousOn.mono htarget)
    (e.symm.injOn.mono htarget)
  have hc : ContinuousOn e (e.symm '' A) :=
    e.continuousOn.mono (image_subset_iff.mpr (htarget.trans e.symm.mapsTo))
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hm) hs,
    Measure.restrict_apply' hm, e.symm_image_eq_source_inter_preimage htarget,
    e.symm_image_eq_source_inter_preimage (inter_subset_right.trans htarget),
    preimage_inter, inter_left_comm]

/-- For a positive continuous area density on a Borel part of a chart target,
two-sided estimates on all sufficiently small pieces with arbitrarily small
distortion identify the pushforward surface measure exactly. -/
theorem chart_measure_map (hA : MeasurableSet A) (htarget : A ⊆ e.target)
    (hpos : ∀ y ∈ A, 0 < J y) (hcont : ContinuousOn J A)
    (hloc : ∀ K : ℝ, 1 < K → ∀ y ∈ A, ∃ U : Set E3, IsOpen U ∧ y ∈ U ∧
      ∀ s : Set E3, MeasurableSet s → s ⊆ A ∩ U →
        surfaceMeasure N (e.symm '' s) ≤
          ENNReal.ofReal K ^ 6 * (ENNReal.ofReal (J y) * surfaceMeasure E3 s) ∧
        ENNReal.ofReal (J y) * surfaceMeasure E3 s ≤
          ENNReal.ofReal K ^ 6 * surfaceMeasure N (e.symm '' s)) :
    Measure.map e ((surfaceMeasure N).restrict (e.symm '' A)) =
      ((surfaceMeasure E3).restrict A).withDensity (fun y => ENNReal.ofReal (J y)) := by
  let μ := Measure.map e ((surfaceMeasure N).restrict (e.symm '' A))
  let ν := (surfaceMeasure E3).withDensity (fun y => ENNReal.ofReal (J y))
  have hscale (K : ℝ) (hK : 1 < K) (y : E3) (hy : y ∈ A) :
      ∃ U : Set E3, IsOpen U ∧ y ∈ U ∧ ∀ s : Set E3, MeasurableSet s → s ⊆ A ∩ U →
        μ s ≤ ENNReal.ofReal K ^ 7 * ν s ∧ ν s ≤ ENNReal.ofReal K ^ 7 * μ s := by
    obtain ⟨U, hU, hyU, hu⟩ := hloc K hK y hy
    have hlt : J y < K * J y := lt_mul_of_one_lt_left (hpos y hy) hK
    have ht : Tendsto J (𝓝[A] y) (𝓝 (J y)) := hcont y hy
    have hn : ∀ᶠ z in 𝓝[A] y, J y < K * J z ∧ J z < K * J y :=
      (tendsto_const_nhds.eventually_lt (ht.const_mul K) hlt).and
        (ht.eventually_lt tendsto_const_nhds hlt)
    obtain ⟨V, hV, hyV, hv⟩ := mem_nhdsWithin.mp hn
    refine ⟨U ∩ V, hU.inter hV, ⟨hyU, hyV⟩, fun s hs hsub => ?_⟩
    have hsubA : s ⊆ A := hsub.trans inter_subset_left
    unfold μ
    rw [chart_measure_map_apply hA htarget hs, inter_eq_self_of_subset_left hsubA]
    exact chart_measure_density hs (zero_le_one.trans hK.le)
      (hu s hs (fun z hz => ⟨hsubA hz, (hsub hz).2.1⟩))
      (fun z hz => hv ⟨(hsub hz).2.2, hsubA hz⟩)
  ext s hs
  rw [← restrict_withDensity hA, Measure.restrict_apply hs]
  have hμ : μ s = μ (s ∩ A) := by
    unfold μ
    rw [chart_measure_map_apply hA htarget hs, chart_measure_map_apply hA htarget (hs.inter hA),
      inter_eq_self_of_subset_left (inter_subset_right (s := s) (t := A))]
  have hh (K : ℝ) (hK : 1 < K) :=
    chart_measure_cover (hscale K hK) (hs.inter hA) inter_subset_right
  exact hμ.trans (le_antisymm (chart_measure_remove_factor fun K hK => (hh K hK).1)
    (chart_measure_remove_factor fun K hK => (hh K hK).2))

end RemovableSingularityLean.LocalGeometry

end
