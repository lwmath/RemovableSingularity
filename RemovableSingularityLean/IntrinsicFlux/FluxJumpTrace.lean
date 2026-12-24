/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxInterfaceTrace
import RemovableSingularityLean.IntrinsicFlux.FluxJumpFinite
import RemovableSingularityLean.IntrinsicFlux.FluxJumpMeasurable

/-!
# The jump mass on the selected cells

§5. Identify the two weights
f²/s and f²κ on the same regular interface. The first is finite
since the support buffer bounds the terminal time away from the top
of each flow strip. Only finiteness is asserted here.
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

open MeasureTheory

/-- The angular sum for a weight, with the original selected fans. -/
@[expose] noncomputable def fluxTraceSum (Z : Set E3) (A : E3 → Q → E3 × E3)
    (T : E3 → ℝ → ℝ) (w : E3 → ℝ) : ℝ≥0∞ :=
  ∑' p : Z, fluxScalarTrace w (fun q => (A p q).1) (T p)

/-- The jump mass and the mixed term, together with the curvature trace. -/
@[expose] def FluxJumpTrace (S Z : Set E3) (s f : E3 → ℝ)
    (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ) : Prop :=
  let w := fun x => f x ^ 2 / s x
  let v := fun x => f x ^ 2 * gapBaseCurvature S x
  FluxWeightedTrace S s f w (fluxTraceSum Z A T w) ∧ fluxTraceSum Z A T w < ⊤ ∧
  FluxWeightedTrace S s f v (fluxTraceSum Z A T v) ∧
  (∀ {ι : Type} {γ : ι → ℝ → E3} {I : ι → Set ℝ}, FluxTraceArcs S s f γ I →
    ∀ i, Measurable ((I i).domRestrict (fun t => Metric.diam (fluxIncoming S s (γ i t))))) ∧
  FluxInterfaceTrace S s f (∑' p : Z, fluxAngularTrace S s f (fun q => (A p q).1) (T p))

theorem flux_jump_trace {S Z V : Set E3} {s f : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {d : ℝ} {δ l : E3 → ℝ}
    (htr : FluxArcTransfer S Z s A T) (hf : ContinuousOn f S)
    (hv : ∀ x ∈ S, f x ≠ 0 → x ∈ V) (hb : ∀ x ∈ S ∩ V, s x ≤ 5/4*d)
    (hZ : Z.Finite) (hd : 0 < d) (hδ : ∀ p ∈ Z, 0 < δ p) (hl : ∀ p ∈ Z, 0 < l p)
    (hA : ∀ p ∈ Z, MassFlowOn S (A p) (Ioo (-δ p) (2*d)))
    (ht : ∀ p ∈ Z, ∀ θ ∈ Ioc (-π) π, T p θ ∈ Ioo 0 (2*d) ∧
      s (A p (T p θ,θ)).1 = l p + T p θ) :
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
    FluxJumpTrace S Z s f A T := by
  intro Y J M hend hn h
  let _ := hZ.fintype
  refine ⟨flux_weighted_trace htr hf hv (fun x _ hx => by simp [hx]) hend hn h,?_,
    flux_weighted_trace htr hf hv (fun x _ hx => by simp [hx]) hend hn h,?_,
    flux_interface_trace htr hf hv hend hn h⟩
  · unfold fluxTraceSum
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro p _
    apply flux_jump_finite (T := T p) (s := s) hd (hδ p p.property)
      (hl p p.property) (hA p p.property) hf
    intro θ hθ
    have hx := (hend (p,θ) ⟨p.property,hθ⟩).1
    exact ⟨(ht p p.property θ hθ).1,(ht p p.property θ hθ).2,
      fun hne => hb _ ⟨hx,hv _ hx hne⟩⟩
  intro ι γ I hg i
  obtain ⟨hm,hne,hi,hr⟩ := hg.2.2 i
  refine flux_jump_measurable htr hδ hA ht hm hne hi hr ?_
  intro t hit
  have hx : γ i t ∈ M := by
    unfold M
    rw [← hg.1]
    exact mem_iUnion.mpr ⟨i,t,hit,rfl⟩
  exact ⟨(h _ hx).1,(h _ hx).2.1⟩

end RemovableSingularityLean.IntrinsicFlux
