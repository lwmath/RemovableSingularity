/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.TotalCurvature
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Fintype.EquivFin

/-!
# Measurability of the boundary counts and the curvature integrals

§3. A cover of the boundary critical points by fibers bounds their
number. To prove measurability we also use the equation Q = 0 on the compact
boundary. §3 uses measurable surface area and squared curvature in
the source charts.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Function

namespace RemovableSingularityLean.FiniteGenus

section ClosedRelation

variable {Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace X] [CompactSpace X] {C : Y → Set X}

private theorem measurable_distinct_tuples
    (hc : IsClosed {z : Y × X | z.2 ∈ C z.1}) (n : ℕ) :
    MeasurableSet {y | ∃ v : Fin n → X, Function.Injective v ∧ ∀ i, v i ∈ C y} := by
  let D := {v : Fin n → X | Function.Injective v}
  let R := {z : Y × (Fin n → X) | ∀ i, z.2 i ∈ C z.1}
  have ho : IsOpen D := by
    have he : D = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {v : Fin n → X | v i ≠ v j} := by
      ext v
      simp only [D, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h _ _ hn he => hn (h he), fun h i j he =>
        Classical.byContradiction fun hn => h i j hn he⟩
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have hr : IsClosed R := by
    simp only [R, ofPred_forall]
    exact isClosed_iInter fun i =>
      IsClosed.preimage (f := fun z : Y × (Fin n → X) => (z.1, z.2 i))
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)) hc
  obtain ⟨K, hk, _, hcov, _⟩ := ho.exists_iUnion_isClosed
  have he : {y | ∃ v : Fin n → X, Function.Injective v ∧ ∀ i, v i ∈ C y} =
      ⋃ k, Prod.fst '' (R ∩ Prod.snd ⁻¹' K k) := by
    ext y
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨k, hvk⟩ := mem_iUnion.mp (show v ∈ ⋃ k, K k from hcov.symm ▸ (show v ∈ D from hv))
      exact mem_iUnion.mpr ⟨k, (y, v), ⟨h, hvk⟩, rfl⟩
    · intro hy
      obtain ⟨k, ⟨y, v⟩, ⟨h, hvk⟩, rfl⟩ := mem_iUnion.mp hy
      exact ⟨v, show v ∈ D from hcov ▸ mem_iUnion.mpr ⟨k, hvk⟩, h⟩
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    (isClosedMap_fst_of_compactSpace _ (hr.inter ((hk k).preimage continuous_snd))).measurableSet

/-- Almost everywhere finite fibers of a closed relation with compact
metric second factor have an a.e. measurable cardinality. -/
theorem aemeasurable_ncard_of_closed_relation {μ : Measure Y}
    (hc : IsClosed {z : Y × X | z.2 ∈ C z.1}) (hf : ∀ᵐ y ∂μ, (C y).Finite) :
    AEMeasurable (fun y => (C y).ncard) μ := by
  apply aemeasurable_to_countable'
  intro n
  apply NullMeasurableSet.congr
    ((measurable_distinct_tuples hc n).diff (measurable_distinct_tuples hc (n + 1))).nullMeasurableSet
  filter_upwards [hf] with y hy
  let _ := hy.fintype
  have he (k : ℕ) :
      (∃ v : Fin k → X, Function.Injective v ∧ ∀ i, v i ∈ C y) ↔ k ≤ (C y).ncard := by
    rw [ncard_eq_toFinset_card _ hy, hy.card_toFinset]
    suffices (∃ v : Fin k → X, Function.Injective v ∧ ∀ i, v i ∈ C y) ↔
        Nonempty (Fin k ↪ C y) by simpa [Function.Embedding.nonempty_iff_card_le] using this
    constructor
    · rintro ⟨v, hv, hc'⟩
      exact ⟨⟨fun i => ⟨v i, hc' i⟩, fun _ _ h => hv (congrArg Subtype.val h)⟩⟩
    · rintro ⟨v⟩
      exact ⟨fun i => v i, fun _ _ h => v.injective (Subtype.ext h), fun i => (v i).2⟩
  change ((y ∈ {y | ∃ v : Fin n → X, Function.Injective v ∧ ∀ i, v i ∈ C y}) ∧
    y ∉ {y | ∃ v : Fin (n + 1) → X, Function.Injective v ∧ ∀ i, v i ∈ C y}) ↔ (C y).ncard = n
  simp only [mem_ofPred_eq, he]
  omega

end ClosedRelation

/-- For the boundary equation Q = 0 the covering estimate in
`boundary_count_integrable` gives a genuine L¹ count with respect to the
charted spherical measure. The critical points are points of the compact
metric boundary X. The charts parametrizing the normal bundle may overlap. -/
theorem integrable_boundary_zeros
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {κ : Type*} [Fintype κ] {K : κ → Set E} {F : κ → E → E}
    (q : κ → E → X) {Q : E × X → ℝ} (hQ : Continuous Q)
    (hK : ∀ i, IsCompact (K i)) (hF : ∀ i, ∀ x ∈ K i, ContDiffAt ℝ 1 (F i) x)
    (hcover : ∀ᵐ y ∂μ, {z | Q (y, z) = 0} ⊆ ⋃ i, q i '' (K i ∩ F i ⁻¹' {y}))
    {w : E → ℝ≥0∞} (hw : Measurable w) {M : ℝ≥0} (hb : ∀ y, w y ≤ M) :
    let b := fun y => {z | Q (y, z) = 0}.ncard
    (∀ᵐ y ∂μ, {z | Q (y, z) = 0}.Finite) ∧ AEMeasurable b μ ∧
      (∫⁻ y, (b y : ℝ≥0∞) * w y ∂μ) < ∞ ∧
      Integrable (fun y => (b y : ℝ)) (μ.withDensity w) := by
  intro b
  obtain ⟨hf, hi⟩ := boundary_count_integrable μ q (fun y => {z | Q (y, z) = 0})
    hK hF hcover hb
  have hm : AEMeasurable b μ := aemeasurable_ncard_of_closed_relation
    (isClosed_eq hQ continuous_const) hf
  have hcast : AEMeasurable (fun y => (b y : ℝ≥0∞)) μ :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp_aemeasurable hm
  refine ⟨hf, hm, hi, ?_⟩
  have hi' : (∫⁻ y, (b y : ℝ≥0∞) ∂μ.withDensity w) < ∞ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hcast]
    simpa only [Pi.mul_apply, mul_comm, b] using hi
  simpa only [ENNReal.toReal_natCast] using
    integrable_toReal_of_lintegral_ne_top
      (hcast.mono_ac (withDensity_absolutelyContinuous _ _)) hi'.ne

/-- Transfer the conclusion of `finite_total_curvature_in_charts` to an
integrable function of the physical surface point. The area formula for
the parametrizations is the measure identity hν. Only the squared norm k
has to be measurable, so choices of principal frames need no regularity. -/
theorem integrable_squared_curvature_of_chart_sum
    {E X ι : Type*} [MeasurableSpace E] [MeasurableSpace X] (μ : Measure E)
    {ν : Measure X} {u : ι → Set E} {a : ι → E → ℝ≥0∞} {p : ι → E → X}
    (hu : ∀ i, MeasurableSet (u i))
    (ha : ∀ i, AEMeasurable (a i) (μ.restrict (u i)))
    (hp : ∀ i, AEMeasurable (p i) (μ.restrict (u i)))
    (hν : ν = Measure.sum (fun i => ((μ.restrict (u i)).withDensity (a i)).map (p i)))
    {k : X → ℝ} (hk : Measurable k)
    {A : ι → E → Matrix (Fin 2) (Fin 2) ℝ}
    (he : ∀ i, ∀ x ∈ u i, k (p i x) = ∑ r, ∑ s, A i x r s ^ 2)
    (ht : (∑' i, ∫⁻ x in u i, ENNReal.ofReal (∑ r, ∑ s, A i x r s ^ 2) * a i x ∂μ) < ∞) :
    Integrable k ν := by
  refine ⟨hk.aestronglyMeasurable, (hasFiniteIntegral_iff_norm k).mpr ?_⟩
  rw [hν, lintegral_sum_measure]
  apply lt_of_eq_of_lt _ ht
  refine tsum_congr fun i => ?_
  have hm : Measurable (fun z => ENNReal.ofReal ‖k z‖) := hk.norm.ennreal_ofReal
  rw [lintegral_map' hm.aemeasurable
    ((hp i).mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => ENNReal.ofReal ‖k (p i x)‖)
      (ha i) (hm.comp_aemeasurable (hp i))]
  refine setLIntegral_congr_fun (hu i) fun x hx => ?_
  have hpos : 0 ≤ ∑ r, ∑ s, A i x r s ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [Pi.mul_apply, Real.norm_eq_abs, he i x hx, abs_of_nonneg hpos,
    mul_comm]

end RemovableSingularityLean.FiniteGenus
