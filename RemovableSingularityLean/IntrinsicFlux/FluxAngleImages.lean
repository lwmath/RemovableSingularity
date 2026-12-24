/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngleSum
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Summing the two angular images of disjoint arcs

§5. An angle and its center determine the
endpoint. Disjoint arc images and injectivity then determine the
parameter. Distinct labels distinguish the two sides at that parameter.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Function MeasureTheory
open scoped ENNReal Real

theorem flux_angle_images {ι : Type} [Countable ι] {Z : Set E3} {M : Set E3}
    {Y : E3 × ℝ → E3} {γ : ι → ℝ → E3} {B : ι → Set ℝ}
    {p : ι → Bool → E3} {a : ι → Bool → ℝ → ℝ} (W : E3 → ℝ → ℝ≥0∞)
    (hu : (⋃ i, γ i '' B i) = M) (hd : Pairwise (Disjoint on fun i => γ i '' B i))
    (hi : ∀ i, MeasurableSet (B i) ∧ InjOn (γ i) (B i))
    (hc : ∀ i b, p i b ∈ Z ∧ ContinuousOn (a i b) (B i))
    (he : ∀ i, ∀ t ∈ B i, ∀ b, a i b t ∈ Ioc (-π) π ∧ Y (p i b,a i b t) = γ i t)
    (hn : ∀ i, ∀ t ∈ B i, Injective fun b => (p i b,a i b t))
    (hf : ∀ i, ∀ t ∈ B i, ∀ q ∈ Z ×ˢ Ioc (-π) π, Y q = γ i t →
      ∃ b, (p i b,a i b t) = q)
    (ha : ∀ z : Z, ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → W z θ ≠ 0 → Y (z,θ) ∈ M) :
    (∑' i : ι, ((∫⁻ θ in a i true '' B i, W (p i true) θ) +
      (∫⁻ θ in a i false '' B i, W (p i false) θ))) =
    ∑' z : Z, ∫⁻ θ in Ioc (-π) π, W z θ := by
  let L := fun i : ι × Bool => a i.1 i.2 '' B i.1
  let P := fun i : ι × Bool => p i.1 i.2
  have hm (i : ι × Bool) : P i ∈ Z ∧ MeasurableSet (L i) ∧ L i ⊆ Ioc (-π) π := by
    rcases i with ⟨i,b⟩
    refine ⟨(hc i b).1,(hi i).1.image_of_continuousOn_injOn (hc i b).2 ?_,?_⟩
    · intro t ht u hu heq
      apply (hi i).2 ht hu
      rw [← (he i t ht b).2,← (he i u hu b).2,heq]
    · rintro _ ⟨t,ht,rfl⟩
      exact (he i t ht b).1
  have hdis : ∀ i j, i ≠ j → P i = P j → Disjoint (L i) (L j) := by
    rintro ⟨i,b⟩ ⟨j,c⟩ hne hp
    change p i b = p j c at hp
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,heq⟩
    change a j c u = a i b t at heq
    have hγ : γ i t = γ j u := by
      rw [← (he i t ht b).2,← (he j u hu c).2,heq,hp]
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (hd h) ⟨t,ht,hγ⟩ ⟨u,hu,rfl⟩
    subst j
    obtain rfl := (hi i).2 ht hu hγ
    exact hne (Prod.ext rfl (hn i t ht (Prod.ext hp heq.symm)))
  have haa : ∀ z : Z, ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → W z θ ≠ 0 →
      ∃ i, P i = z.val ∧ θ ∈ L i := by
    intro z
    filter_upwards [ha z] with θ h hθ hw
    obtain ⟨i,t,ht,hγ⟩ := mem_iUnion.mp (show Y (z,θ) ∈ ⋃ i, γ i '' B i by
      rw [hu]; exact h hθ hw)
    obtain ⟨b,hb⟩ := hf i t ht (z,θ) ⟨z.property,hθ⟩ hγ.symm
    exact ⟨(i,b),congrArg Prod.fst hb,t,ht,congrArg Prod.snd hb⟩
  rw [← flux_angle_sum_eq W hm hdis haa, tsum_prod']
  apply tsum_congr
  intro i
  rw [tsum_fintype,Fintype.sum_bool]

end RemovableSingularityLean.IntrinsicFlux
