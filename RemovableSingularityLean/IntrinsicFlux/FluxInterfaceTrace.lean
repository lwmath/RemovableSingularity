/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcSum
import RemovableSingularityLean.IntrinsicFlux.FluxRegularPartition

/-!
# The weighted interface integral as a sum over regular arcs

§5. Describe the integral against the
jump times arclength directly in arc parameters on the regular part
where the test is nonzero. There exists such a disjoint partition,
and every such partition gives the same value. Vertex parameters are
negligible in the angular integral.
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

/-- A disjoint parametrization for the weighted trace. Countability is imposed at summation. -/
@[expose] def FluxTraceArcs (S : Set E3) (s f : E3 → ℝ) {ι : Type}
    (γ : ι → ℝ → E3) (I : ι → Set ℝ) : Prop :=
  (⋃ i, γ i '' I i) = {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0} ∧
  Pairwise (Disjoint on fun i => γ i '' I i) ∧
  ∀ i, MeasurableSet (I i) ∧ (I i).Nonempty ∧ InjOn (γ i) (I i) ∧
    ∀ t ∈ I i, DifferentiableAt ℝ (γ i) t ∧ deriv (γ i) t ≠ 0 ∧
      DifferentiableAt ℝ (s ∘ γ i) t ∧ ∀ᶠ u in 𝓝 t, γ i u ∈ S

/-- The integral of f²sκ² against the jump times arclength is m. -/
@[expose] def FluxInterfaceTrace (S : Set E3) (s f : E3 → ℝ) (m : ℝ≥0∞) : Prop :=
  (∃ (N : Set ℕ) (γ : N → ℝ → E3) (I : N → Set ℝ), FluxTraceArcs S s f γ I) ∧
  ∀ {ι : Type} [Countable ι] {γ : ι → ℝ → E3} {I : ι → Set ℝ}, FluxTraceArcs S s f γ I →
    (∑' i, ∫⁻ t in I i, fluxArcDensity S s f (γ i) t) = m

/-- A scalar weight integrated over the nonzero part of the test against jump arclength. -/
@[expose] def FluxWeightedTrace (S : Set E3) (s f w : E3 → ℝ) (m : ℝ≥0∞) : Prop :=
  (∃ (N : Set ℕ) (γ : N → ℝ → E3) (I : N → Set ℝ), FluxTraceArcs S s f γ I) ∧
  ∀ {ι : Type} [Countable ι] {γ : ι → ℝ → E3} {I : ι → Set ℝ}, FluxTraceArcs S s f γ I →
    (∑' i, ∫⁻ t in I i, fluxWeightedDensity S s w (γ i) t) = m

theorem flux_weighted_trace {S Z V : Set E3} {s f w : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (htr : FluxArcTransfer S Z s A T) (hf : ContinuousOn f S)
    (hv : ∀ x ∈ S, f x ≠ 0 → x ∈ V) (hwf : ∀ x ∈ S, f x = 0 → w x = 0) :
    let Y := fluxEndpoint A T
    let J := Z ×ˢ Ioc (-π) π
    let M := {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0}
    (∀ q ∈ J, (Y q).1 ∈ fluxInterface S s) →
    (∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ∀ p ∈ Z, (Y (p,θ)).1 ∈ V → ¬ fluxVertex S s (Y (p,θ)).1) →
    (∀ x ∈ M,
      let F := {q ∈ J | (Y q).1 = x}
      BijOn (fun q => (Y q).2) F (fluxIncoming S s x) ∧ (∃ q r, q ≠ r ∧ F = {q,r}) ∧
      ∃ γ : ℝ → E3, γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧ deriv γ 0 ≠ 0 ∧
        ContDiffAt ℝ 2 (s ∘ γ) 0 ∧
        (∀ᶠ t in 𝓝 0, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t)) ∧
        ∃ z : E3 → ℝ, Continuous z ∧ z x = 0 ∧ (∀ᶠ t in 𝓝 0, z (γ t) = t) ∧
          ∀ᶠ y in 𝓝[fluxInterface S s] x, γ (z y) = y) →
    FluxWeightedTrace S s f w
      (∑' p : Z, fluxScalarTrace w (fun q => (A p q).1) (T p)) := by
  intro Y J M hend hn h
  refine ⟨flux_regular_partition hf (fun x hx => (h x hx).2.2),?_⟩
  intro ι _ γ I hg
  refine flux_arc_sum (f := w) htr hg.1 hg.2.1 hg.2.2
    (fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩) ?_
  intro z
  filter_upwards [hn] with θ hθ ht hw
  have he := hend (z,θ) ⟨z.property,ht⟩
  have hne : f (Y (z,θ)).1 ≠ 0 := by
    intro hz
    have hz' : w (A z (T z θ,θ)).1 = 0 := hwf _ he.1 hz
    exact hw (by simp [fluxScalarWeight,hz'])
  exact ⟨he,hθ ht z z.property (hv _ he.1 hne),hne⟩

theorem flux_interface_trace {S Z V : Set E3} {s f : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (htr : FluxArcTransfer S Z s A T) (hf : ContinuousOn f S)
    (hv : ∀ x ∈ S, f x ≠ 0 → x ∈ V) :
    let Y := fluxEndpoint A T
    let J := Z ×ˢ Ioc (-π) π
    let M := {x ∈ fluxInterface S s | ¬ fluxVertex S s x ∧ f x ≠ 0}
    (∀ q ∈ J, (Y q).1 ∈ fluxInterface S s) →
    (∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ∀ p ∈ Z, (Y (p,θ)).1 ∈ V → ¬ fluxVertex S s (Y (p,θ)).1) →
    (∀ x ∈ M,
      let F := {q ∈ J | (Y q).1 = x}
      BijOn (fun q => (Y q).2) F (fluxIncoming S s x) ∧ (∃ q r, q ≠ r ∧ F = {q,r}) ∧
      ∃ γ : ℝ → E3, γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧ deriv γ 0 ≠ 0 ∧
        ContDiffAt ℝ 2 (s ∘ γ) 0 ∧
        (∀ᶠ t in 𝓝 0, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t)) ∧
        ∃ z : E3 → ℝ, Continuous z ∧ z x = 0 ∧ (∀ᶠ t in 𝓝 0, z (γ t) = t) ∧
          ∀ᶠ y in 𝓝[fluxInterface S s] x, γ (z y) = y) →
    FluxInterfaceTrace S s f
      (∑' p : Z, fluxAngularTrace S s f (fun q => (A p q).1) (T p)) := by
  intro Y J M hend hn h
  exact flux_weighted_trace (w := fun x => f x ^ 2 * s x * gapBaseCurvature S x ^ 2)
    htr hf hv (fun x _ hx => by simp [hx]) hend hn h

end RemovableSingularityLean.IntrinsicFlux
