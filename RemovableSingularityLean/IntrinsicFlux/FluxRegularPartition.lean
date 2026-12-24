/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRegularArc
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic.Choose

/-!
# A disjoint parametrization of the regular interface under a test

§5. Shrink charts before extracting a countable
subcover. Remove earlier ambient open sets on each parameter domain.
No ambient measurability of the cut locus is needed.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Function
open Filter Topology
open scoped ContDiff

theorem flux_regular_partition {S : Set E3} {s f : E3 → ℝ} (hf : ContinuousOn f S) :
    let M := {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0}
    (∀ x ∈ M, ∃ γ : ℝ → E3, γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ContDiffAt ℝ 2 (s ∘ γ) 0 ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t)) ∧
      ∃ z : E3 → ℝ, Continuous z ∧ z x = 0 ∧ (∀ᶠ t in 𝓝 0, z (γ t) = t) ∧
        ∀ᶠ y in 𝓝[fluxInterface S s] x, γ (z y) = y) →
    ∃ (N : Set ℕ) (γ : N → ℝ → E3) (I : N → Set ℝ),
      (⋃ i, γ i '' I i) = M ∧ Pairwise (Disjoint on fun i => γ i '' I i) ∧
      ∀ i, MeasurableSet (I i) ∧ (I i).Nonempty ∧ InjOn (γ i) (I i) ∧
        ∀ t ∈ I i, DifferentiableAt ℝ (γ i) t ∧ deriv (γ i) t ≠ 0 ∧
          DifferentiableAt ℝ (s ∘ γ i) t ∧ ∀ᶠ u in 𝓝 t, γ i u ∈ S := by
  classical
  intro M h
  rcases M.eq_empty_or_nonempty with hem | hn
  · refine ⟨∅,fun _ _ => 0,fun _ => ∅,?_,?_,?_⟩
    · simp [hem]
    · intro i
      exact False.elim i.property
    · intro i
      exact False.elim i.property
  let : Nonempty M := hn.to_subtype
  have h' (x : M) : ∃ (γ : ℝ → E3) (W : Set E3), IsOpen W ∧ x.val ∈ W ∧
        ∃ I : Set ℝ, IsOpen I ∧ InjOn γ I ∧ γ '' I = fluxInterface S s ∩ W ∧
          ∀ t ∈ I, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t) ∧ f (γ t) ≠ 0 ∧
            DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧ DifferentiableAt ℝ (s ∘ γ) t ∧
              ∀ᶠ u in 𝓝 t, γ u ∈ S := by
    obtain ⟨γ,h₀,hγ,hd,hs,hm,z,hz,hz₀,hl,hr⟩ := h x x.property
    obtain ⟨W,hw,hx,I,ho,hi,he,hg⟩ := flux_regular_arc x.property.1 x.property.2.1
      h₀ hγ hd hs hm hz hz₀ hl hr hf x.property.2.2
    exact ⟨γ,W,hw,hx,I,ho,hi,he,hg⟩
  choose γ W hw hx I ho hi he hg using h'
  obtain ⟨a,ha⟩ := (IsLindelof.of_coe (s := M)).indexed_countable_subcover W hw
    (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  let U := fun n => W (a n)
  let B := fun n => I (a n) ∩ γ (a n) ⁻¹' disjointed U n
  let N := {n | (B n).Nonempty}
  refine ⟨N,fun i => γ (a i),fun i => B i,?_,?_,?_⟩
  · ext x
    constructor
    · intro h
      obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp h
      obtain ⟨h₁,h₂,h₃,_⟩ := hg (a i) t ht.1
      exact ⟨h₁,h₂,h₃⟩
    intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, disjointed U n by
      rw [iUnion_disjointed]; exact ha h)
    obtain ⟨t,ht,he'⟩ := (show x ∈ γ (a n) '' I (a n) by
      rw [he]; exact ⟨h.1,disjointed_subset U n hn⟩)
    have ht' : t ∈ B n := ⟨ht,mem_preimage.mpr (he'.symm ▸ hn)⟩
    exact mem_iUnion.mpr ⟨⟨n,t,ht'⟩,t,ht',he'⟩
  · intro i j hij
    apply (disjoint_disjointed U (show i.val ≠ j.val from fun he => hij (Subtype.ext he))).mono
    · rintro _ ⟨t,ht,rfl⟩
      exact ht.2
    · rintro _ ⟨t,ht,rfl⟩
      exact ht.2
  intro i
  refine ⟨?_,i.property,(hi _).mono inter_subset_left,fun t ht => (hg _ t ht.1).2.2.2⟩
  have hc : ContinuousOn (γ (a i)) (I (a i)) :=
    fun t ht => (hg _ t ht).2.2.2.1.continuousAt.continuousWithinAt
  have hm := MeasurableSet.disjointed (f := U) (fun n => (hw (a n)).measurableSet) i
  have hpre := hm.preimage (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  have hset := (MeasurableEmbedding.subtype_coe (ho (a i)).measurableSet).measurableSet_image' hpre
  convert hset using 1
  ext t
  exact ⟨fun h => ⟨⟨t,h.1⟩,h.2,rfl⟩,by rintro ⟨t,h,rfl⟩; exact ⟨t.property,h⟩⟩

end RemovableSingularityLean.IntrinsicFlux
