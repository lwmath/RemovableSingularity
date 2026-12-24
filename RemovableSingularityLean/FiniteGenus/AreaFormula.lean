/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Multiplicity in the change of variables for the direction maps

For §3. In equal-dimensional coordinates
we need to count all the preimages, even when the map is many-to-one. The weight
on the target allows for the area density of a spherical chart.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Function

namespace RemovableSingularityLean.FiniteGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E} {f : E → E}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem injectivity_radius_of_det (A : E →L[ℝ] E) :
    ∃ r : ℝ≥0, r ≠ 0 ∧ (A.det ≠ 0 → ∀ (u : Set E) (g : E → E),
      ApproximatesLinearOn g A u r → InjOn g u) := by
  by_cases h : A.det = 0
  · exact ⟨1, one_ne_zero, fun ha => (ha h).elim⟩
  let B := A.toContinuousLinearEquivOfDetNeZero h
  rcases B.subsingleton_or_nnNorm_symm_pos with hsub | hpos
  · exact ⟨1, one_ne_zero, fun _ _ _ hg =>
      ApproximatesLinearOn.injOn (f' := B) hg (.inl hsub)⟩
  obtain ⟨r, hr, hsmall⟩ := exists_between (inv_pos.mpr hpos)
  exact ⟨r, hr.ne', fun _ _ _ hg =>
    ApproximatesLinearOn.injOn (f' := B) hg (.inr hsmall)⟩

private theorem regular_partition (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) :
    ∃ p : ℕ → Set E, (⋃ i, p i) = s ∧ Pairwise (Disjoint on p) ∧
      (∀ i, MeasurableSet (p i)) ∧ ∀ i, InjOn f (p i) := by
  choose r hr hinj using injectivity_radius_of_det (E := E)
  obtain ⟨t, A, hd, hm, hcov, ht, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s (fderiv ℝ f)
      (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt) r hr
  refine ⟨fun i => s ∩ t i, ?_, ?_, fun i => hs.inter (hm i), ?_⟩
  · rw [← inter_iUnion, inter_eq_left.mpr hcov]
  · exact fun i j hij => (hd hij).mono inter_subset_right inter_subset_right
  · intro i
    rcases s.eq_empty_or_nonempty with hempty | hne
    · simp [hempty]
    obtain ⟨x, hx, heq⟩ := hA hne i
    exact hinj (A i) (heq.symm ▸ hdet x hx) _ _ (ht i)

private theorem fiber_count_indicator (hf : InjOn f s) (y : E) :
    Measure.count (s ∩ f ⁻¹' {y}) = (f '' s).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  by_cases h : y ∈ f '' s
  · obtain ⟨x, hx, rfl⟩ := h
    have heq : s ∩ f ⁻¹' {f x} = {x} := by
      ext z
      exact ⟨fun hz => hf hz.1 hx hz.2, fun hz => by
        rw [mem_singleton_iff.mp hz]
        exact ⟨hx, rfl⟩⟩
    rw [heq, Measure.count_singleton, indicator_of_mem (mem_image_of_mem f hx)]
  · have heq : s ∩ f ⁻¹' {y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨x, hx.1, hx.2⟩
    rw [heq, measure_empty, indicator_of_notMem h]

variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]

private theorem regular_area_formula (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hdet : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun y => Measure.count (s ∩ f ⁻¹' {y}) * w y) ∧
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * w (f x) ∂μ) =
      ∫⁻ y, Measure.count (s ∩ f ⁻¹' {y}) * w y ∂μ := by
  obtain ⟨p, hp, hd, hm, hinj⟩ := regular_partition hs hf hdet
  have hdiff (i : ℕ) (x : E) (hx : x ∈ p i) :
      HasFDerivWithinAt f (fderiv ℝ f x) (p i) x :=
    (hf x (hp ▸ mem_iUnion.mpr ⟨i, hx⟩)).hasFDerivAt.hasFDerivWithinAt
  have him (i : ℕ) := measurable_image_of_fderivWithin (hm i) (hdiff i) (hinj i)
  have heq : (fun y => Measure.count (s ∩ f ⁻¹' {y}) * w y) =
      fun y => ∑' i, (f '' p i).indicator w y := by
    funext y
    have hdis : Pairwise (Disjoint on fun i => p i ∩ f ⁻¹' {y}) :=
      fun i j hij => (hd hij).mono inter_subset_left inter_subset_left
    have hsingle (i : ℕ) : (p i ∩ f ⁻¹' {y}).Subsingleton :=
      fun _ hx _ hz => hinj i hx.1 hz.1 ((show f _ = y from hx.2).trans
        (show f _ = y from hz.2).symm)
    rw [← hp, iUnion_inter, measure_iUnion hdis (fun i => (hsingle i).measurableSet),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i => ?_
    rw [fiber_count_indicator (hinj i)]
    by_cases h : y ∈ f '' p i <;> simp [h]
  rw [heq]
  refine ⟨Measurable.tsum (fun i => hw.indicator (him i)), ?_⟩
  rw [← hp, lintegral_iUnion hm hd, lintegral_tsum
    (fun i => (hw.indicator (him i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [lintegral_indicator (him i),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hm i) (hdiff i) (hinj i)]

/-- Weighted equal-dimensional area formula in coordinates. No injectivity,
finiteness of the fibers or a priori measurability of the count is required.
The determinant and the counting measure use the same domain coordinates. -/
theorem area_formula_count (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun y => Measure.count (s ∩ f ⁻¹' {y}) * w y) μ ∧
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * w (f x) ∂μ) =
      ∫⁻ y, Measure.count (s ∩ f ⁻¹' {y}) * w y ∂μ := by
  let c := s ∩ {x | (fderiv ℝ f x).det = 0}
  have hd : Measurable (fun x => (fderiv ℝ f x).det) :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)
  have hc : MeasurableSet c := hs.inter (measurableSet_eq_fun hd measurable_const)
  have hnull : μ (f '' c) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ f)
      (fun x hx => (hf x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx.2)
  have heq : (fun y => Measure.count ((s \ c) ∩ f ⁻¹' {y}) * w y) =ᵐ[μ]
      fun y => Measure.count (s ∩ f ⁻¹' {y}) * w y := by
    have havoid : ∀ᵐ y ∂μ, y ∉ f '' c := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using hnull
    filter_upwards [havoid] with y hy
    have hset : (s \ c) ∩ f ⁻¹' {y} = s ∩ f ⁻¹' {y} := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hxc => hy ⟨x, hxc, h.2⟩⟩, h.2⟩⟩
    rw [hset]
  obtain ⟨hm, harea⟩ := regular_area_formula μ (hs.diff hc)
    (fun x hx => hf x hx.1) (fun _ hx h => hx.2 ⟨hx.1, h⟩) hw
  refine ⟨hm.aemeasurable.congr heq, ?_⟩
  have hz : (∫⁻ x in c, ENNReal.ofReal |(fderiv ℝ f x).det| * w (f x) ∂μ) = 0 := by
    refine setLIntegral_eq_zero hc fun x hx => ?_
    simp [show (fderiv ℝ f x).det = 0 from hx.2]
  have hsplit : s = (s \ c) ∪ c := (sdiff_union_of_subset inter_subset_left).symm
  conv_lhs => rw [hsplit, lintegral_union hc disjoint_sdiff_left, hz, add_zero]
  exact harea.trans (lintegral_congr_ae heq)

variable {ι X : Type*} [Countable ι] [MeasurableSpace X] [MeasurableSingletonClass X]

private theorem count_disjoint_images {u : ι → Set E} {p : ι → E → X}
    (hi : ∀ i, InjOn (p i) (u i)) (hd : Pairwise (Disjoint on fun i => p i '' u i)) :
    Measure.count (⋃ i, p i '' u i) = ∑' i, Measure.count (u i) := by
  by_cases h : ∀ i, (u i).Finite
  · rw [measure_iUnion hd (fun i => ((h i).image _).measurableSet)]
    refine tsum_congr fun i => ?_
    rw [Measure.count_apply ((h i).image _).measurableSet,
      Measure.count_apply (h i).measurableSet, (hi i).encard_image]
  · obtain ⟨i, hinf⟩ := not_forall.mp h
    have hu : (⋃ j, p j '' u j).Infinite :=
      ((infinite_image_iff (hi i)).mpr hinf).mono (subset_iUnion _ i)
    rw [Measure.count_apply_infinite hu,
      tsum_eq_top_of_eq_top ⟨i, Measure.count_apply_infinite hinf⟩]

/-- Count a direction once for each physical point over it, in a countable
disjoint decomposition by source charts. This applies to the circle bundle
over the boundary as well as a local choice of unit normal on the surface. -/
theorem area_formula_charts {u : ι → Set E} {p : ι → E → X} {F : ι → E → E}
    (hu : ∀ i, MeasurableSet (u i)) (hi : ∀ i, InjOn (p i) (u i))
    (hd : Pairwise (Disjoint on fun i => p i '' u i))
    (hF : ∀ i, ∀ x ∈ u i, DifferentiableAt ℝ (F i) x)
    {w : E → ℝ≥0∞} (hw : Measurable w) :
    let N := fun y => Measure.count (⋃ i, p i '' (u i ∩ F i ⁻¹' {y}))
    AEMeasurable (fun y => N y * w y) μ ∧
    (∑' i, ∫⁻ x in u i, ENNReal.ofReal |(fderiv ℝ (F i) x).det| * w (F i x) ∂μ) =
      ∫⁻ y, N y * w y ∂μ := by
  intro N
  have heq : (fun y => N y * w y) =
      fun y => ∑' i, Measure.count (u i ∩ F i ⁻¹' {y}) * w y := by
    funext y
    have hsub (i : ι) : p i '' (u i ∩ F i ⁻¹' {y}) ⊆ p i '' u i :=
      image_mono inter_subset_left
    rw [ENNReal.tsum_mul_right]
    exact congrArg (· * w y) (count_disjoint_images (p := p) (u := fun i => u i ∩ F i ⁻¹' {y})
      (fun i => (hi i).mono inter_subset_left) (fun i j hij => (hd hij).mono (hsub i) (hsub j)))
  have ha (i : ι) := area_formula_count μ (hu i) (hF i) hw
  rw [heq]
  refine ⟨AEMeasurable.tsum (fun i => (ha i).1), ?_⟩
  rw [lintegral_tsum (fun i => (ha i).1)]
  exact tsum_congr fun i => (ha i).2

end RemovableSingularityLean.FiniteGenus
