/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngleSubstitution
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring

/-!
# The two angular integrals on one interface piece

§5. Both orderings give half the weighted
arclength integral. The same center may appear twice.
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

theorem flux_arc_integral {S : Set E3} {s : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {J : Set (E3 × ℝ)} {p p' : E3} {I : Set ℝ}
    {G : E3 × ℝ → E3 → Q} {γ : ℝ → E3} {α β : ℝ → ℝ} {l l' : ℝ}
    (hi : InjOn (fluxEndpoint A T) J)
    (hc : ∀ q ∈ J, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q))
    (hI : MeasurableSet I) (hγ : InjOn γ I) (hα : ContinuousOn α I) (hβ : ContinuousOn β I)
    (hg : ∀ t ∈ I, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
      DifferentiableAt ℝ (s ∘ γ) t ∧ ∀ᶠ u in 𝓝 t, γ u ∈ S) :
    let Y := fluxEndpoint A T
    let X := fun p z => (A p z).1
    let q := fun t => (p,α t)
    let r := fun t => (p',β t)
    (∀ t ∈ I, q t ∈ J ∧ r t ∈ J ∧ q t ≠ r t ∧ (Y (q t)).1 = γ t ∧
      (Y (r t)).1 = γ t ∧ s (γ t) = l + T p (α t) ∧ s (γ t) = l' + T p' (β t)) →
    ∀ f : E3 → ℝ,
      (∫⁻ θ in α '' I, fluxScalarWeight f (X p) (T p θ,θ)) +
        (∫⁻ θ in β '' I, fluxScalarWeight f (X p') (T p' θ,θ)) =
      ∫⁻ t in I, E (f (γ t) *
        (‖(Y (q t)).2 - (Y (r t)).2‖ * ‖deriv γ t‖)) := by
  intro Y X q r h f
  have ha := flux_angle_substitution (p := p) (r := r) (l := l) hi hc hI hγ hα hg
    (fun t ht => by
      obtain ⟨a,b,c,d,e,g,_⟩ := h t ht
      exact ⟨a,b,c,d,e,g⟩) f
  have hb := flux_angle_substitution (p := p') (r := q) (l := l') hi hc hI hγ hβ hg
    (fun t ht => by
      obtain ⟨a,b,c,d,e,_,g⟩ := h t ht
      exact ⟨b,a,c.symm,e,d,g⟩) f
  rw [ha,hb]
  let w := fun t => f (γ t)
  let g := fun t => E (w t * (‖(Y (q t)).2 - (Y (r t)).2‖ / 2 * ‖deriv γ t‖))
  have he : (fun t => E (w t * (‖(Y (r t)).2 - (Y (q t)).2‖ / 2 * ‖deriv γ t‖))) = g := by
    funext t
    unfold g
    rw [norm_sub_rev]
  change (∫⁻ t in I, g t) + (∫⁻ t in I, E (w t *
    (‖(Y (r t)).2 - (Y (q t)).2‖ / 2 * ‖deriv γ t‖))) = _
  rw [he,← two_mul,← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  apply lintegral_congr
  intro t
  unfold g w
  have htwo (b : ℝ) : 2 * E b = E (2 * b) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [htwo]
  congr 1
  ring

end RemovableSingularityLean.IntrinsicFlux
