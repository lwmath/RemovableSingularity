/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.IntrinsicFlux.FluxCrossingArea
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Weighted crossings on a partition of the regular interface

§5. Disjoint arc images and injective parametrizations count
each physical point on the level exactly once. On each arc the
height derivative is bounded by the speed, so summing the area
formula gives the arclength bound.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory Function
open scoped ENNReal

local notation "E" => ENNReal.ofReal

private theorem flux_crossing_fibers {M : Set E3} {ι : Type} {γ : ι → ℝ → E3}
    {I : ι → Set ℝ} (hu : (⋃ i, γ i '' I i) = M)
    (hd : Pairwise (Disjoint on fun i => γ i '' I i))
    (hi : ∀ i, InjOn (γ i) (I i)) (s : E3 → ℝ) (w : E3 → ℝ≥0∞) (r : ℝ) :
    (∑' x : {x // x ∈ M ∧ s x = r}, w x) =
      ∑' i, ∑' t : {t // t ∈ I i ∧ (s ∘ γ i) t = r}, w (γ i t) := by
  let J := fun i => {t ∈ I i | (s ∘ γ i) t = r}
  let U := fun i => γ i '' J i
  have he : {x ∈ M | s x = r} = ⋃ i, U i := by
    ext x
    constructor
    · rintro ⟨hx,hr⟩
      obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp (hu.symm ▸ hx)
      exact mem_iUnion.mpr ⟨i,t,⟨ht,hr⟩,rfl⟩
    intro hx
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hx
    exact ⟨hu ▸ mem_iUnion.mpr ⟨i,t,ht.1,rfl⟩,ht.2⟩
  have hsub (i) : U i ⊆ γ i '' I i := image_mono (sep_subset _ _)
  have hsep : Pairwise (Disjoint on U) :=
    fun i j hij => (hd hij).mono (hsub i) (hsub j)
  change (∑' x : {x ∈ M | s x = r}, w x) = ∑' i, ∑' t : J i, w (γ i t)
  rw [he,tsum_iUnion_eq_tsum w U hsep]
  refine tsum_congr fun i => ?_
  have hinj : InjOn (γ i) (J i) := (hi i).mono (sep_subset _ _)
  exact (tsum_comp_eq_tsum_of_bijective hinj.bijOn_image.bijective (fun x => w x)).symm

theorem flux_crossing_partition {M : Set E3} {s : E3 → ℝ} {ι : Type} [Countable ι]
    {γ : ι → ℝ → E3} {I : ι → Set ℝ} (hu : (⋃ i, γ i '' I i) = M)
    (hd : Pairwise (Disjoint on fun i => γ i '' I i))
    (hg : ∀ i, MeasurableSet (I i) ∧ InjOn (γ i) (I i) ∧
      ∀ t ∈ I i, DifferentiableAt ℝ (s ∘ γ i) t)
    {w : E3 → ℝ≥0∞} (hw : ∀ i, Measurable ((I i).domRestrict (w ∘ γ i)))
    (hb : ∀ i, ∀ t ∈ I i, |deriv (s ∘ γ i) t| ≤ ‖deriv (γ i) t‖) :
    let N := fun r => ∑' x : {x // x ∈ M ∧ s x = r}, w x
    AEMeasurable N volume ∧ (∫⁻ r, N r) ≤
      ∑' i, ∫⁻ t in I i, w (γ i t) * E ‖deriv (γ i) t‖ := by
  intro N
  let u := fun i => (I i).indicator (w ∘ γ i)
  have hm (i) : Measurable (u i) := by
    refine measurable_of_restrict_of_restrict_compl (hg i).1 ?_ ?_
    · have he : (I i).domRestrict (u i) = (I i).domRestrict (w ∘ γ i) :=
        funext fun t => indicator_of_mem t.property _
      rw [he]
      exact hw i
    have he : (I i)ᶜ.domRestrict (u i) = fun _ => 0 :=
      funext fun t => indicator_of_notMem t.property _
    rw [he]
    exact measurable_const
  let V := fun i r => ∑' t : {t // t ∈ I i ∧ (s ∘ γ i) t = r}, u i t
  have hN : N = fun r => ∑' i, V i r := by
    funext r
    refine (flux_crossing_fibers hu hd (fun i => (hg i).2.1) s w r).trans ?_
    exact tsum_congr fun i => tsum_congr fun t =>
      (indicator_of_mem t.property.1 (w ∘ γ i)).symm
  have ha (i) := flux_crossing_area (hg i).1 (hg i).2.2 (hm i)
  have hV (i) : AEMeasurable (V i) volume := (ha i).1
  rw [hN]
  refine ⟨AEMeasurable.tsum hV,?_⟩
  rw [lintegral_tsum hV]
  refine tsum_le_tsum fun i => (ha i).2.trans_le ?_
  refine setLIntegral_mono' (hg i).1 fun t ht => ?_
  rw [show u i t = w (γ i t) from indicator_of_mem ht _]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hb i t ht)) _

end RemovableSingularityLean.IntrinsicFlux
