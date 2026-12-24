/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartMetric
public import RemovableSingularityLean.LocalGeometry.ChartComparison

/-!
# Uniform comparability of area on a compact subchart

§2. Compare secants with the linearized chart on
each member of a finite cover. Summing the local bounds by subadditivity
allows arbitrary subsets, including sets without a tangent plane.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set MeasureTheory
open scoped Bundle ContDiff Manifold ENNReal

local notation "I₃" => 𝓘(ℝ, E3)

private theorem finite_cover_image_le {M ι : Type*} [EMetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (f : E3 → M) {s : Set E3} {I : Finset ι} {U : ι → Set E3}
    (hcover : s ⊆ ⋃ i ∈ I, U i) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {a : ℝ≥0∞}
    (h : ∀ i, surfaceMeasure M (f '' (s ∩ U i)) ≤ ENNReal.ofReal (c i) * a) :
    surfaceMeasure M (f '' s) ≤ ENNReal.ofReal (1 + ∑ i ∈ I, c i) * a := by
  have hsub : f '' s ⊆ ⋃ i ∈ I, f '' (s ∩ U i) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hiI, hu⟩ := mem_iUnion.mp hi
    exact mem_biUnion hiI ⟨x, ⟨hx, hu⟩, rfl⟩
  calc
    _ ≤ surfaceMeasure M (⋃ i ∈ I, f '' (s ∩ U i)) := measure_mono hsub
    _ ≤ ∑ i ∈ I, surfaceMeasure M (f '' (s ∩ U i)) :=
      measure_biUnion_finset_le I (fun i => f '' (s ∩ U i))
    _ ≤ ∑ i ∈ I, ENNReal.ofReal (c i) * a := Finset.sum_le_sum (fun i _ => h i)
    _ = ENNReal.ofReal (∑ i ∈ I, c i) * a := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hc i), Finset.sum_mul]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) _

private theorem linear_edist_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    {D : ℝ} (hD : ‖L‖ ≤ D) (x y : V) :
    edist (L x) (L y) ≤ ENNReal.ofReal D * edist x y := by
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← map_sub]
  refine (L.le_opENorm _).trans (mul_le_mul_left ?_ _)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hD

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {e : OpenPartialHomeomorph N E3}

private theorem chart_area_bounds_local
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {y : E3} (hy : y ∈ e.target) :
    ∃ U : Set E3, IsOpen U ∧ y ∈ U ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ s : Set E3, s ⊆ U →
      surfaceMeasure N (e.symm '' s) ≤ ENNReal.ofReal c * surfaceMeasure E3 s ∧
      surfaceMeasure E3 s ≤ ENNReal.ofReal c * surfaceMeasure N (e.symm '' s) := by
  obtain ⟨U, hU, hyU, _, hpair⟩ := chart_metric_comparison he hs hy one_lt_two
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨he.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  let L : E3 ≃L[ℝ] TangentSpace I₃ (e.symm y) :=
    (NormedSpace.fromTangentSpace y).symm.trans (hd.symm.mfderiv hy)
  let D := max ‖L.toContinuousLinearMap‖ ‖L.symm.toContinuousLinearMap‖
  have hD : 0 ≤ D := (norm_nonneg L.toContinuousLinearMap).trans (le_max_left _ _)
  have hk : 0 ≤ 2 * D := mul_nonneg zero_le_two hD
  have h₁ (x z : E3) : edist (L x) (L z) ≤ ENNReal.ofReal D * edist x z :=
    linear_edist_le L.toContinuousLinearMap (le_max_left _ _) x z
  have h₂ (x z : E3) : edist x z ≤ ENNReal.ofReal D * edist (L x) (L z) := by
    simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using
      linear_edist_le L.symm.toContinuousLinearMap (le_max_right _ _) (L x) (L z)
  refine ⟨U, hU, hyU, (2 * D) ^ 2, sq_nonneg _, fun s hsub => ?_⟩
  rw [ENNReal.ofReal_pow hk]
  constructor
  · have h : ∀ x ∈ s, ∀ z ∈ s,
        edist (e.symm x) (e.symm z) ≤ ENNReal.ofReal (2 * D) * edist (id x) (id z) := by
      intro x hx z hz
      rw [ENNReal.ofReal_mul zero_le_two, mul_assoc]
      exact (hpair x (hsub hx) z (hsub hz)).1.trans (mul_le_mul_right (h₁ x z) _)
    simpa only [image_id] using chart_area_le hk h
  · have h : ∀ x ∈ s, ∀ z ∈ s,
        edist (id x) (id z) ≤ ENNReal.ofReal (2 * D) * edist (e.symm x) (e.symm z) := by
      intro x hx z hz
      rw [ENNReal.ofReal_mul zero_le_two, mul_comm (ENNReal.ofReal 2), mul_assoc]
      exact (h₂ x z).trans (mul_le_mul_right (hpair x (hsub hx) z (hsub hz)).2 _)
    simpa only [image_id] using chart_area_le hk h

/-- A single finite constant compares the two normalized surface measures
on every subset of a compact subchart, without a regularity assumption. -/
theorem chart_area_bounds
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ e.target) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : Set E3, s ⊆ k →
      surfaceMeasure N (e.symm '' s) ≤ ENNReal.ofReal C * surfaceMeasure E3 s ∧
      surfaceMeasure E3 s ≤ ENNReal.ofReal C * surfaceMeasure N (e.symm '' s) := by
  choose U ho hy hU using (fun y : k => chart_area_bounds_local he hs (hsub y.2))
  choose c hc h using hU
  obtain ⟨I, hI⟩ := hk.elim_finite_subcover U ho
    (fun y hy' => mem_iUnion.mpr ⟨⟨y, hy'⟩, hy _⟩)
  refine ⟨1 + ∑ i ∈ I, c i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hc i),
    fun s hsk => ?_⟩
  constructor
  · exact finite_cover_image_le e.symm (hsk.trans hI) hc fun i =>
      (h i (s ∩ U i) inter_subset_right).1.trans
        (mul_le_mul_right (measure_mono inter_subset_left) _)
  · have hl (i : k) : surfaceMeasure E3 (id '' (s ∩ U i)) ≤
        ENNReal.ofReal (c i) * surfaceMeasure N (e.symm '' s) := by
      rw [image_id]
      exact (h i (s ∩ U i) inter_subset_right).2.trans
        (mul_le_mul_right (measure_mono (image_mono inter_subset_left)) _)
    simpa only [image_id] using finite_cover_image_le id (hsk.trans hI) hc hl

end RemovableSingularityLean.LocalGeometry

end
