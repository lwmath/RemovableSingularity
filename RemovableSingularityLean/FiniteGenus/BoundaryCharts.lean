/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.MeasuredCurvature

/-!
# Boundary exceptions in a direction chart

§3. Exclude images of the outer boundary under both tangency
maps. For the boundary critical count, restrict Q = 0 to a closed target
piece before applying the compact bundle charts.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace RemovableSingularityLean.FiniteGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- A differentiable parametrized curve has null image in a target chart
of dimension at least two. Compose with a coordinate projection and use
the same equal-dimensional Sard theorem as for the tangency maps. -/
theorem curve_image_null (π₁ : E →L[ℝ] ℝ) (hπ : Function.Surjective π₁)
    {v : E} (hv : v ≠ 0) (hker : π₁ v = 0)
    {s : Set ℝ} {γ : ℝ → E} (hγ : ∀ t ∈ s, DifferentiableAt ℝ γ t) :
    μ (γ '' s) = 0 := by
  let D := fun x => (fderiv ℝ γ (π₁ x)).comp π₁
  have he : γ '' s = (γ ∘ π₁) '' (π₁ ⁻¹' s) := by
    rw [image_comp, image_preimage_eq _ hπ]
  rw [he]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := D)
    (fun x hx => ((hγ _ hx).hasFDerivAt.comp x π₁.hasFDerivAt).hasFDerivWithinAt) ?_
  intro x _
  by_contra hn
  have hi : Function.Injective (D x) := ((D x).toContinuousLinearEquivOfDetNeZero hn).injective
  exact hv (hi (by simp [D, hker]))

/-- For any countable cover by boundary arcs in two real coordinates,
almost every direction misses every arc. The index may include both signs. -/
theorem ae_avoid_boundary_arcs {ι : Type*} [Countable ι]
    (ν : Measure (ℝ × ℝ)) [Measure.IsAddHaarMeasure ν]
    {s : ι → Set ℝ} {γ : ι → ℝ → ℝ × ℝ}
    (hγ : ∀ i, ∀ t ∈ s i, DifferentiableAt ℝ (γ i) t) :
    ∀ᵐ y ∂ν, ∀ i, y ∉ γ i '' s i := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  simp only [not_not, ofPred_mem_eq]
  exact curve_image_null ν (ContinuousLinearMap.fst ℝ ℝ ℝ) (fun x => ⟨(x, 0), rfl⟩)
    (v := (0, 1)) (by simp) rfl (hγ i)

/-- Only zeros over D must be covered by the compact bundle charts.
The unrestricted equation need not be continuous outside D and may have
arbitrary fibers there. The zero extension of the count can be used
directly in `integrated_saddle_bound`. -/
theorem integrable_boundary_zeros_on
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {κ : Type*} [Fintype κ] {K : κ → Set E} {F : κ → E → E}
    {D : Set E} (hd : IsClosed D) (q : κ → E → X) {Q : E × X → ℝ}
    (hQ : ContinuousOn Q (D ×ˢ univ))
    (hK : ∀ i, IsCompact (K i)) (hF : ∀ i, ∀ x ∈ K i, ContDiffAt ℝ 1 (F i) x)
    (hcover : ∀ᵐ y ∂μ.restrict D, {z | Q (y, z) = 0} ⊆ ⋃ i, q i '' (K i ∩ F i ⁻¹' {y}))
    {w : E → ℝ≥0∞} (hw : Measurable w) {M : ℝ≥0} (hb : ∀ y, w y ≤ M) :
    let b := fun y => {z | y ∈ D ∧ Q (y, z) = 0}.ncard
    (∀ᵐ y ∂μ.restrict D, {z | Q (y, z) = 0}.Finite) ∧ AEMeasurable b μ ∧
      (∫⁻ y, (b y : ℝ≥0∞) * w y ∂μ) < ∞ ∧
      Integrable (fun y => (b y : ℝ)) (μ.withDensity w) := by
  intro b
  let C := fun y => {z | y ∈ D ∧ Q (y, z) = 0}
  have hc : IsClosed {z : E × X | z.2 ∈ C z.1} := by
    obtain ⟨A, ha, he⟩ := continuousOn_iff_isClosed.mp hQ _ (isClosed_singleton (x := 0))
    have hset : {z : E × X | z.2 ∈ C z.1} = Q ⁻¹' {0} ∩ (D ×ˢ univ) := by
      ext z
      simp [C, and_comm]
    rw [hset, he]
    exact ha.inter (hd.prod isClosed_univ)
  have hcov : ∀ᵐ y ∂μ, C y ⊆ ⋃ i, q i '' (K i ∩ F i ⁻¹' {y}) := by
    filter_upwards [(ae_restrict_iff' hd.measurableSet).mp hcover] with y hy
    exact fun z hz => hy hz.1 hz.2
  obtain ⟨hf, hi⟩ := boundary_count_integrable μ q C hK hF hcov hb
  have hm : AEMeasurable b μ := aemeasurable_ncard_of_closed_relation hc hf
  have hcast : AEMeasurable (fun y => (b y : ℝ≥0∞)) μ :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp_aemeasurable hm
  refine ⟨?_, hm, hi, ?_⟩
  · rw [ae_restrict_iff' hd.measurableSet]
    filter_upwards [hf] with y hy
    exact fun h => hy.subset fun z hz => ⟨h, hz⟩
  · have hi' : (∫⁻ y, (b y : ℝ≥0∞) ∂μ.withDensity w) < ∞ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hcast]
      simpa only [Pi.mul_apply, mul_comm, b, C] using hi
    simpa only [ENNReal.toReal_natCast] using
      integrable_toReal_of_lintegral_ne_top
        (hcast.mono_ac (withDensity_absolutelyContinuous _ _)) hi'.ne

end RemovableSingularityLean.FiniteGenus
