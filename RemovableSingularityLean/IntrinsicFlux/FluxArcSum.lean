/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSidePartition
import RemovableSingularityLean.IntrinsicFlux.FluxAngleImages
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalCell
import Mathlib.Tactic.Choose

/-!
# Summation over a regular interface partition

§5. Refine each arc by its angular chart
pairs. The refined images are disjoint, and the two labels exhaust
every terminal fiber. Summing recovers the angular integral, including
the case of an empty family of arcs.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory Function

/-- Integral of a scalar against the terminal angular density. -/
@[expose] noncomputable def fluxScalarTrace (w : E3 → ℝ) (X : Q → E3) (T : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc (-π) π, fluxScalarWeight w X (T θ,θ)

theorem flux_arc_sum {S Z M : Set E3} {s f : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {ι : Type} [Countable ι] {γ : ι → ℝ → E3} {I : ι → Set ℝ}
    (htr : FluxArcTransfer S Z s A T) (hu : (⋃ i, γ i '' I i) = M)
    (hd : Pairwise (Disjoint on fun i => γ i '' I i))
    (hg : ∀ i, MeasurableSet (I i) ∧ (I i).Nonempty ∧ InjOn (γ i) (I i) ∧
      ∀ t ∈ I i, DifferentiableAt ℝ (γ i) t ∧ deriv (γ i) t ≠ 0 ∧
        DifferentiableAt ℝ (s ∘ γ i) t ∧ ∀ᶠ u in 𝓝 t, γ i u ∈ S) :
    let Y := fluxEndpoint A T
    let J := Z ×ˢ Ioc (-π) π
    let W := fun p θ => fluxScalarWeight f (fun q => (A p q).1) (T p θ,θ)
    (∀ x ∈ M,
      let F := {q ∈ J | (Y q).1 = x}
      BijOn (fun q => (Y q).2) F (fluxIncoming S s x) ∧
      ∃ q r, q ≠ r ∧ F = {q,r}) →
    (∀ z : Z, ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → W z θ ≠ 0 → (Y (z,θ)).1 ∈ M) →
    (∑' i, ∫⁻ t in I i, fluxWeightedDensity S s f (γ i) t) =
    ∑' z : Z, fluxScalarTrace f (fun q => (A z q).1) (T z) := by
  intro Y J W h ha
  have hm (i) (t) (ht : t ∈ I i) : γ i t ∈ M := hu ▸ mem_iUnion.mpr ⟨i,t,ht,rfl⟩
  choose B p a he hdis hB using fun i =>
    flux_side_partition f htr (hg i).1 (hg i).2.1 (hg i).2.2.1 (hg i).2.2.2
      (fun t ht => h _ (hm i t ht))
  have hs (i n) : B i n ⊆ I i := he i ▸ subset_iUnion (B i) n
  let C := fun j : ι × ℕ => B j.1 j.2
  let Γ := fun j : ι × ℕ => γ j.1
  have hcov : (⋃ j, Γ j '' C j) = M := by
    rw [iUnion_prod']
    simp only [Γ,C,← image_iUnion,he]
    exact hu
  have hsep : Pairwise (Disjoint on fun j => Γ j '' C j) := by
    rintro ⟨i,n⟩ ⟨j,m⟩ hne
    by_cases hij : i = j
    · subst j
      apply disjoint_left.mpr
      rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,heq⟩
      have he' : u = t := (hg i).2.2.1 (hs i m hu) (hs i n ht) heq
      subst u
      exact disjoint_left.mp (hdis i (show n ≠ m from fun h => hne (Prod.ext rfl h))) ht hu
    exact (hd hij).mono (image_mono (hs i n)) (image_mono (hs j m))
  have hsum := flux_angle_images (p := fun j => p j.1 j.2) (a := fun j => a j.1 j.2)
    (Y := fun q => (Y q).1) W hcov hsep
    (fun j => ⟨(hB j.1 j.2).1,(hg j.1).2.2.1.mono (hs j.1 j.2)⟩)
    (fun j => (hB j.1 j.2).2.1) (fun j => (hB j.1 j.2).2.2.1)
    (fun j => (hB j.1 j.2).2.2.2.1) (fun j => (hB j.1 j.2).2.2.2.2.1) ha
  refine Eq.trans ?_ hsum
  rw [tsum_prod']
  apply tsum_congr
  intro i
  rw [← he i,lintegral_iUnion (fun n => (hB i n).1) (hdis i)]
  exact tsum_congr fun n => (hB i n).2.2.2.2.2.symm

end RemovableSingularityLean.IntrinsicFlux
