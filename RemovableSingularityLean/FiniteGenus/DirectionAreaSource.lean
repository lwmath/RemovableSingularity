/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionAreaSphere
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.NormNum

/-!
# Surface measure in the tangency area estimate

§3. Use the Lipschitz bound in normal graph coordinates to control
surface area by parameter area. A countable disjoint refinement counts
each physical point only once, without an orientation or finite-end
hypothesis.
-/

public section

open Set Metric Filter Topology MeasureTheory NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace Function

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Σ₁" => (sphere (0 : E3) 1)

variable {T : Set E3} {k : E3 → ℝ} {C : ℝ}

/-- The measure estimate for the parametrization needs only a Lipschitz
upper bound on the actual measurable piece. -/
private theorem source_area_le {u : Set Plane} {p : Plane → E3}
    (hu : MeasurableSet u) (hp : LipschitzOnWith 2 p u) :
    (μH[2] : Measure E3).restrict (p '' u) ≤
      (2 ^ 2 : ℝ≥0∞) • Measure.map p ((μH[2] : Measure Plane).restrict u) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable (hp.continuousOn.aemeasurable hu) hs,
    Measure.restrict_apply' hu]
  have hsub : s ∩ p '' u ⊆ p '' (p ⁻¹' s ∩ u) := by
    rintro y ⟨hy, a, ha, rfl⟩
    exact ⟨a, ⟨hy, ha⟩, rfl⟩
  refine (measure_mono hsub).trans ?_
  simpa only [ENNReal.rpow_two, ENNReal.coe_ofNat] using
    (hp.mono (inter_subset_right (s := p ⁻¹' s))).hausdorffMeasure_image_le (d := 2) (by norm_num)

private theorem source_integral_le {u : Set Plane} {p : Plane → E3} {F : Plane → Plane}
    (hk : Measurable k) (hu : MeasurableSet u) (hp : LipschitzOnWith 2 p u)
    (hbound : ∀ a ∈ u, ‖k (p a)‖ ≤ C * |(fderiv ℝ F a).det|) :
    (∫⁻ y in p '' u, ENNReal.ofReal ‖k y‖ ∂μH[2]) ≤
      (2 ^ 2 * ENNReal.ofReal C) * ∫⁻ a in u, ENNReal.ofReal |(fderiv ℝ F a).det| ∂μH[2] := by
  have hm : Measurable (fun y => ENNReal.ofReal ‖k y‖) := hk.norm.ennreal_ofReal
  refine (lintegral_mono' (source_area_le hu hp) le_rfl).trans ?_
  rw [lintegral_smul_measure, lintegral_map' hm.aemeasurable (hp.continuousOn.aemeasurable hu),
    mul_assoc, ← lintegral_const_mul' (ENNReal.ofReal C) _ (by finiteness)]
  refine mul_le_mul_right ?_ _
  refine setLIntegral_mono' hu fun a ha => (ENNReal.ofReal_le_ofReal (hbound a ha)).trans ?_
  rw [ENNReal.ofReal_mul' (abs_nonneg _)]

private theorem measurable_piece {p : Plane → E3} {u : Set Plane}
    (hu : MeasurableSet u) (hp : ContinuousOn p u) (hT : MeasurableSet T) :
    MeasurableSet (u ∩ p ⁻¹' T) := by
  classical
  have hm : Measurable (u.piecewise p (fun _ => 0)) :=
    hp.measurable_piecewise continuousOn_const hu
  have he : u ∩ p ⁻¹' T = u ∩ (u.piecewise p (fun _ => 0)) ⁻¹' T := by
    ext a
    by_cases h : a ∈ u <;> simp [h]
  rw [he]
  exact hu.inter (hm hT)

private theorem disjoint_pieces (hT : MeasurableSet T) (hne : T.Nonempty)
    {Good : (Plane → E3) → (Plane → Plane) → Plane → Prop}
    (hloc : ∀ x ∈ T, ∃ (p : Plane → E3) (F : Plane → Plane) (t : Set Plane),
      IsOpen t ∧ LipschitzOnWith 2 p t ∧ InjOn p t ∧
      (∀ᶠ y in 𝓝 x, y ∈ T → y ∈ p '' t) ∧ ∀ a ∈ t, p a ∈ T → Good p F a) :
    ∃ (p : ℕ → Plane → E3) (F : ℕ → Plane → Plane) (u : ℕ → Set Plane),
      (∀ i, MeasurableSet (u i)) ∧ (∀ i, LipschitzOnWith 2 (p i) (u i)) ∧
      (∀ i, InjOn (p i) (u i)) ∧ Pairwise (Disjoint on fun i => p i '' u i) ∧
      (⋃ i, p i '' u i) = T ∧ ∀ i, ∀ a ∈ u i, Good (p i) (F i) a := by
  let : Nonempty T := hne.to_subtype
  choose p F t ht hp hi hcov hgood using fun x : T => hloc x x.property
  let V := fun x : T => interior {y | y ∈ T → y ∈ p x '' t x}
  obtain ⟨i, hiV⟩ := (HereditarilyLindelofSpace.isLindelof T).indexed_countable_subcover
    V (fun _ => isOpen_interior) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hcov ⟨x, hx⟩)⟩)
  let W := disjointed (V ∘ i)
  have hw : T ⊆ ⋃ j, W j := by
    unfold W
    rw [iUnion_disjointed]
    exact hiV
  have hm : ∀ j, MeasurableSet (W j) :=
    MeasurableSet.disjointed (f := V ∘ i) (fun _ => isOpen_interior.measurableSet)
  let u := fun j => t (i j) ∩ p (i j) ⁻¹' (T ∩ W j)
  have he (j) : p (i j) '' u j = T ∩ W j := by
    apply Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      exact ha.2
    · intro y hy
      have hy' : y ∈ V (i j) := disjointed_subset (V ∘ i) j hy.2
      have h : y ∈ T → y ∈ p (i j) '' t (i j) := interior_subset hy'
      obtain ⟨a, ha, rfl⟩ := h hy.1
      exact ⟨a, ⟨ha, hy⟩, rfl⟩
  refine ⟨p ∘ i, F ∘ i, u, fun j => measurable_piece (ht (i j)).measurableSet
    (hp (i j)).continuousOn (hT.inter (hm j)), fun j => (hp (i j)).mono inter_subset_left,
    fun j => (hi (i j)).mono inter_subset_left, ?_, ?_,
    fun j a ha => hgood (i j) a ha.1 ha.2.1⟩
  · exact pairwise_disjoint_mono (disjoint_disjointed (V ∘ i)) fun j =>
      (he j).subset.trans inter_subset_right
  · simp only [Function.comp_apply, he, ← inter_iUnion, inter_eq_left.mpr hw]

variable {ι : Type*} [Fintype ι] {P : ι → E3 → Plane} {θ : ι → Plane → E3}
    {D : ι → Set Plane} {Z : E3 → Set E3}

/-- Surface integrability from local control by angular Jacobians. Source
pieces can shrink arbitrarily near the puncture. No lower bound on their
radii and no uniform estimate on local inverse projections is needed. -/
theorem integrable_of_local_angular_bound (hT : MeasurableSet T) (hk : ContinuousOn k T)
    (hatlas : ∀ i, angular_patch (P i) (θ i) (D i))
    (hloc : ∀ x ∈ T, ∃ (p : Plane → E3) (F : Plane → Plane) (t : Set Plane),
      IsOpen t ∧ LipschitzOnWith 2 p t ∧ InjOn p t ∧
      (∀ᶠ y in 𝓝 x, y ∈ T → y ∈ p '' t) ∧ ∀ a ∈ t, p a ∈ T →
        DifferentiableAt ℝ F a ∧ ‖k (p a)‖ ≤ C * |(fderiv ℝ F a).det| ∧
        ∃ i, F a ∈ D i ∧ p a ∈ Z (θ i (F a)))
    (g₀ : ℕ) {b : E3 → ℕ} (hb : IntegrableOn (fun e => (b e : ℝ)) Σ₁ μH[2])
    (hZ : ∀ᵐ e ∂(μH[2] : Measure E3).restrict Σ₁,
      (Z e).Finite ∧ (Z e).ncard ≤ 6 * g₀ + 6 * b e) :
    IntegrableOn k T μH[2] := by
  classical
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h]
    exact integrableOn_empty
  obtain ⟨p, F, u, hu, hp, hi, hd, he, hg⟩ := disjoint_pieces hT h
    (Good := fun p F a => DifferentiableAt ℝ F a ∧ ‖k (p a)‖ ≤ C * |(fderiv ℝ F a).det| ∧
      ∃ i, F a ∈ D i ∧ p a ∈ Z (θ i (F a))) hloc
  have ha := finite_angular_area (F := F) hatlas hu hi hd
    (fun j a h => (hg j a h).1) (fun j a h => (hg j a h).2.2) g₀ hb hZ
  let f := T.piecewise k (fun _ => 0)
  have hf : Measurable f := hk.measurable_piecewise continuousOn_const hT
  have hf' (x) (hx : x ∈ T) : f x = k x := piecewise_eq_of_mem _ _ _ hx
  suffices hh : IntegrableOn f T μH[2] from hh.congr_fun hf' hT
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
  rw [← he]
  refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
  have hlim := ENNReal.mul_lt_top (a := 2 ^ 2 * ENNReal.ofReal C) (by finiteness) ha
  rw [← ENNReal.tsum_mul_left] at hlim
  refine lt_of_le_of_lt (tsum_le_tsum fun j => ?_) hlim
  refine source_integral_le (F := F j) hf (hu j) (hp j) (fun a h => ?_)
  have hx : p j a ∈ T := he ▸ mem_iUnion.mpr ⟨j, a, h, rfl⟩
  rw [hf' _ hx]
  exact (hg j a h).2.1

end RemovableSingularityLean.FiniteGenus
