/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcIntegral
import RemovableSingularityLean.IntrinsicFlux.FluxArcCover
import RemovableSingularityLean.IntrinsicFlux.FluxPositionMeasurable

/-!
# Transfer from terminal angles to a regular arc

§5. A single partition works simultaneously
for all weights. The two labels are continuous only on their own
measurable piece. No differentiability of the last minimizing time
is used.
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

/-- Two angular traces give the weighted arclength integral on every piece
of an injectively parametrized arc with two distinct arrivals. -/
@[expose] def FluxArcTransfer (S Z : Set E3) (s : E3 → ℝ)
    (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ) : Prop :=
  let Y := fluxEndpoint A T
  let X := fun p z => (A p z).1
  let J := Z ×ˢ Ioc (-π) π
  ∀ {γ : ℝ → E3} {I : Set ℝ}, MeasurableSet I → I.Nonempty → InjOn γ I →
    (∀ t ∈ I, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧ DifferentiableAt ℝ (s ∘ γ) t ∧
      ∀ᶠ u in 𝓝 t, γ u ∈ S) →
    (∀ t ∈ I, ∃ q ∈ J, ∃ r ∈ J, q ≠ r ∧ (Y q).1 = γ t ∧ (Y r).1 = γ t) →
    ∃ (B : ℕ → Set ℝ) (p p' : ℕ → E3) (a b : ℕ → ℝ → ℝ),
      (⋃ n, B n) = I ∧ Pairwise (Disjoint on B) ∧
      ∀ n, p n ∈ Z ∧ p' n ∈ Z ∧ MeasurableSet (B n) ∧
        ContinuousOn (a n) (B n) ∧ ContinuousOn (b n) (B n) ∧
        let q := fun t => (p n,a n t)
        let r := fun t => (p' n,b n t)
        (∀ t ∈ B n, q t ∈ J ∧ r t ∈ J ∧ q t ≠ r t ∧ (Y (q t)).1 = γ t ∧
          (Y (r t)).1 = γ t) ∧
        ∀ f : E3 → ℝ,
          (∫⁻ θ in a n '' B n, fluxScalarWeight f (X (p n)) (T (p n) θ,θ)) +
            (∫⁻ θ in b n '' B n, fluxScalarWeight f (X (p' n)) (T (p' n) θ,θ)) =
          ∫⁻ t in B n, E (f (γ t) *
            (‖(Y (q t)).2 - (Y (r t)).2‖ * ‖deriv γ t‖))

theorem flux_arc_transfer {S Z : Set E3} {s : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {G : E3 × ℝ → E3 → Q} {d : ℝ} {l δ : E3 → ℝ}
    (hZ : Z.Countable) (hi : InjOn (fluxEndpoint A T) (Z ×ˢ Ioc (-π) π))
    (hc : ∀ q ∈ Z ×ˢ Ioc (-π) π, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q))
    (hδ : ∀ p ∈ Z, 0 < δ p) (hA : ∀ p ∈ Z, MassFlowOn S (A p) (Ioo (-δ p) (2*d)))
    (hm : ∀ p ∈ Z, UpperSemicontinuousOn (T p) (Ioc (-π) π))
    (ht : ∀ p ∈ Z, ∀ θ ∈ Ioc (-π) π, T p θ ∈ Ioo 0 (2*d) ∧
      s (A p (T p θ,θ)).1 = l p + T p θ) : FluxArcTransfer S Z s A T := by
  intro γ I hI hn hγ hg harr
  have hf := fun p (hp : p ∈ Z) => flux_position_measurable (hδ p hp) (hA p hp)
    (hm p hp) (fun θ hθ => (ht p hp θ hθ).1)
  obtain ⟨B,p,p',a,b,he,hdis,hB⟩ := flux_arc_cover hZ hI hn
    (show ContinuousOn γ I from fun t h => (hg t h).1.continuousAt.continuousWithinAt)
    hc (fun p h => (hf p h).1) (fun p h => (hf p h).2) harr
  refine ⟨B,p,p',a,b,he,hdis,?_⟩
  intro n
  obtain ⟨hp,hp',hM,ha,hb,h⟩ := hB n
  have hsub : B n ⊆ I := he ▸ subset_iUnion B n
  refine ⟨hp,hp',hM,ha,hb,h,flux_arc_integral (p := p n) (p' := p' n)
    (l := l (p n)) (l' := l (p' n))
    hi hc hM (hγ.mono hsub) ha hb (fun t h => hg t (hsub h)) ?_⟩
  intro t hit
  obtain ⟨hq,hr,hne,hq',hr'⟩ := h t hit
  refine ⟨hq,hr,hne,hq',hr',?_,?_⟩
  · rw [← hq']
    exact (ht _ hp _ hq.2).2
  · rw [← hr']
    exact (ht _ hp' _ hr.2).2

end RemovableSingularityLean.IntrinsicFlux
