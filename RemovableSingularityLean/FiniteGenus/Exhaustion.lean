/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Order.Interval.Set.Infinite

/-!
# Compact regular cuts of a punctured surface

§3. Work in a compact ambient window K containing
the outer boundary. The only possible missing point in that window is p.
Local parametrizations with two signs suffice throughout.
-/

public section

open Set Filter
open scoped Topology

namespace RemovableSingularityLean.FiniteGenus

variable {X : Type*} [TopologicalSpace X] {K S Z : Set X} {p : X} {u : X → ℝ}

/-- The positive superlevels stay away from the puncture. The relative
closedness assumption is the restriction of properness to the window. -/
theorem compact_positive_superlevel (hK : IsCompact K)
    (hS : closure S ∩ (K \ {p}) ⊆ S) (hu : ContinuousOn u K) (hp : u p = 0)
    {t : ℝ} (ht : 0 < t) : IsCompact {x ∈ S ∩ K | t ≤ u x} := by
  obtain ⟨C, hc, he⟩ := continuousOn_iff_isClosed.mp hu _ (isClosed_Ici (a := t))
  have hcut : {x ∈ S ∩ K | t ≤ u x} = closure S ∩ (u ⁻¹' Ici t ∩ K) := by
    ext x
    constructor
    · exact fun h => ⟨subset_closure h.1.1, h.2, h.1.2⟩
    rintro ⟨hx, htx, hk⟩
    refine ⟨⟨hS ⟨hx, hk, ?_⟩, hk⟩, htx⟩
    intro heq
    have hu' : t ≤ u x := htx
    rw [mem_singleton_iff.mp heq, hp] at hu'
    exact ht.not_ge hu'
  rw [hcut, he]
  exact (hK.inter_left hc).inter_left isClosed_closure

/-- A locally finite critical set intersects each compact cut in a finite
set, without any restriction on the number of connected components. -/
theorem finite_positive_saddles (hK : IsCompact K)
    (hS : closure S ∩ (K \ {p}) ⊆ S) (hu : ContinuousOn u K) (hp : u p = 0)
    (hZ : Z ⊆ S ∩ K) (hlocal : ∀ x ∈ S ∩ K, ∃ V ∈ 𝓝[S ∩ K] x, (Z ∩ V).Finite)
    {t : ℝ} (ht : 0 < t) : {x ∈ Z | t ≤ u x}.Finite := by
  have hc := compact_positive_superlevel hK hS hu hp ht
  have he : {x ∈ Z | t ≤ u x} = Z ∩ {x ∈ S ∩ K | t ≤ u x} := by
    ext x
    exact ⟨fun h => ⟨h.1, hZ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [he]
  refine hc.induction_on (p := fun W => (Z ∩ W).Finite) (by simp)
    (fun _ _ h hfin => hfin.subset (inter_subset_inter_right _ h)) ?_ ?_
  · intro s t hs ht
    rw [inter_union_distrib_left]
    exact hs.union ht
  · intro x hx
    obtain ⟨V, hv, hf⟩ := hlocal x hx.1
    exact ⟨V, nhdsWithin_mono _ (show {z ∈ S ∩ K | t ≤ u z} ⊆ S ∩ K from
      fun _ h => h.1) hv, hf⟩

/-- For either signed height, a regular cut can be taken between ε/2
and ε. It avoids both the interior and boundary critical values. -/
theorem exists_regular_positive_cut (hK : IsCompact K)
    (hS : closure S ∩ (K \ {p}) ⊆ S) (hu : ContinuousOn u K) (hp : u p = 0)
    (hZ : Z ⊆ S ∩ K) (hlocal : ∀ x ∈ S ∩ K, ∃ V ∈ 𝓝[S ∩ K] x, (Z ∩ V).Finite)
    {B : Set X} (hB : B.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ t ∉ u '' (Z ∪ B) ∧
      IsCompact {x ∈ S ∩ K | t ≤ u x} ∧ {x ∈ Z | t ≤ u x}.Finite := by
  have hf := finite_positive_saddles hK hS hu hp hZ hlocal (half_pos hε)
  obtain ⟨t, ht, havoid⟩ := (Ioo_infinite (half_lt_self hε)).exists_notMem_finite
    ((hf.union hB).image u)
  have ht₀ := (half_pos hε).trans ht.1
  refine ⟨t, ht₀, ht.2, ?_, compact_positive_superlevel hK hS hu hp ht₀,
    finite_positive_saddles hK hS hu hp hZ hlocal ht₀⟩
  rintro ⟨x, hx, rfl⟩
  exact havoid ⟨x, hx.imp_left (fun h => ⟨h, ht.1.le⟩), rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem regular_fiber_locally_subsingleton {f : E → E} {x y : E}
    (hf : ContDiffAt ℝ 1 f x) (hreg : f x = y → (fderiv ℝ f x).det ≠ 0) :
    ∃ V ∈ 𝓝 x, (V ∩ f ⁻¹' {y}).Subsingleton := by
  by_cases h : f x = y
  · let D := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (hreg h)
    have hd : HasFDerivAt f (D : E →L[ℝ] E) x :=
      (hf.differentiableAt one_ne_zero).hasFDerivAt
    let e := hf.toOpenPartialHomeomorph f hd one_ne_zero
    refine ⟨e.source, e.open_source.mem_nhds (hf.mem_toOpenPartialHomeomorph_source hd
      one_ne_zero), ?_⟩
    exact fun a ha b hb => e.injOn ha.1 hb.1
      ((show f a = y from ha.2).trans (show f b = y from hb.2).symm)
  · refine ⟨f ⁻¹' {y}ᶜ, hf.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds h), ?_⟩
    exact fun _ ha _ _ => (ha.1 ha.2).elim

/-- On one surface patch the two tangency maps account for all saddle
points. At a regular direction each sign contributes at most one point
in a sufficiently small neighborhood, also at the outer boundary. -/
theorem local_finiteness_of_regular_signs {x : X} {q : X → E} {y : E} {f g : E → E}
    {V : Set X} (hv : V ∈ 𝓝[S] x) (hq : ContinuousWithinAt q S x) (hi : InjOn q V)
    (hcov : ∀ z ∈ Z ∩ V, f (q z) = y ∨ g (q z) = y)
    (hf : ContDiffAt ℝ 1 f (q x)) (hg : ContDiffAt ℝ 1 g (q x))
    (hfreg : f (q x) = y → (fderiv ℝ f (q x)).det ≠ 0)
    (hgreg : g (q x) = y → (fderiv ℝ g (q x)).det ≠ 0) :
    ∃ W ∈ 𝓝[S] x, (Z ∩ W).Finite := by
  obtain ⟨A, ha, ha'⟩ := regular_fiber_locally_subsingleton hf hfreg
  obtain ⟨B, hb, hb'⟩ := regular_fiber_locally_subsingleton hg hgreg
  refine ⟨V ∩ q ⁻¹' (A ∩ B), inter_mem hv (hq.preimage_mem_nhdsWithin (inter_mem ha hb)), ?_⟩
  apply (finite_image_iff (hi.mono (inter_subset_right.trans inter_subset_left))).mp
  apply (ha'.finite.union hb'.finite).subset
  rintro _ ⟨z, ⟨hz, hzv, hqz⟩, rfl⟩
  rcases hcov z ⟨hz, hzv⟩ with h | h
  · exact .inl ⟨hqz.1, h⟩
  · exact .inr ⟨hqz.2, h⟩

end RemovableSingularityLean.FiniteGenus
