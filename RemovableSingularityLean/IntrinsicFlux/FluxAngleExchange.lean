/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngleSubstitution
public import RemovableSingularityLean.IntrinsicFlux.FluxCellMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Comparing angular integrals across an interface arc

§5. Transport the first weight to the arc
using its inverse parametrization. The two angular substitutions give
the same half-jump factor. Compare the transported weight with the
second one only on the paired labels.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

theorem flux_angle_exchange {S : Set E3} {s : E3 → ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} {J : Set (E3 × ℝ)} {p p' : E3} {I : Set ℝ}
    {G : E3 × ℝ → E3 → Q} {γ : ℝ → E3} {α β : ℝ → ℝ} {l l' : ℝ}
    (hi : InjOn (fluxEndpoint A T) J)
    (hc : ∀ q ∈ J, FluxAngleChart S s (A q.1) (T q.1 q.2,q.2) (G q))
    (hI : MeasurableSet I) (hγ : InjOn γ I) (hα : ContinuousOn α I) (hβ : ContinuousOn β I)
    (hg : ∀ t ∈ I, DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧
      DifferentiableAt ℝ (s ∘ γ) t ∧ ∀ᶠ u in 𝓝 t, γ u ∈ S) :
    let Y := fluxEndpoint A T
    let _X := fun p z => (A p z).1
    let q := fun t => (p,α t)
    let r := fun t => (p',β t)
    (∀ t ∈ I, q t ∈ J ∧ r t ∈ J ∧ q t ≠ r t ∧ (Y (q t)).1 = γ t ∧
      (Y (r t)).1 = γ t ∧ s (γ t) = l + T p (α t) ∧ s (γ t) = l' + T p' (β t)) →
    ∀ U V : (E3 × ℝ) → ℝ, (∀ t ∈ I, U (q t) ≤ V (r t)) →
      (∫⁻ θ in α '' I, E (U (p,θ) * fluxPolarDensity (A p) (T p θ,θ))) ≤
        ∫⁻ θ in β '' I, E (V (p',θ) * fluxPolarDensity (A p') (T p' θ,θ)) := by
  intro Y X q r h U V hUV
  let f := fun x => U (q (Function.invFunOn γ I x))
  have hf (t) (ht : t ∈ I) : f (γ t) = U (q t) := by
    unfold f
    rw [hγ.leftInvOn_invFunOn ht]
  have ha := flux_angle_substitution (p := p) (r := r) (l := l) hi hc hI hγ hα hg
    (fun t ht => by
      obtain ⟨a,b,c,d,e,g,_⟩ := h t ht
      exact ⟨a,b,c,d,e,g⟩) f
  have hb := flux_angle_substitution (p := p') (r := q) (l := l') hi hc hI hγ hβ hg
    (fun t ht => by
      obtain ⟨a,b,c,d,e,_,g⟩ := h t ht
      exact ⟨b,a,c.symm,e,d,g⟩) f
  have hm (z : E3) {σ : ℝ → ℝ} (hσ : ContinuousOn σ I)
      (he : ∀ t ∈ I, X z (T z (σ t),σ t) = γ t) : MeasurableSet (σ '' I) := by
    apply hI.image_of_continuousOn_injOn hσ
    intro t ht u hu heq
    apply hγ ht hu
    rw [← he t ht, ← he u hu, heq]
  have hx (t) (ht : t ∈ I) : X p (T p (α t),α t) = γ t := (h t ht).2.2.2.1
  have hy (t) (ht : t ∈ I) : X p' (T p' (β t),β t) = γ t := (h t ht).2.2.2.2.1
  calc
    _ ≤ ∫⁻ θ in α '' I, fluxScalarWeight f (X p) (T p θ,θ) := by
      apply setLIntegral_mono' (hm p hα hx)
      rintro _ ⟨t,ht,rfl⟩
      rw [fluxScalarWeight, hx t ht, hf t ht]
      exact le_rfl
    _ = ∫⁻ θ in β '' I, fluxScalarWeight f (X p') (T p' θ,θ) := by
      rw [ha, hb]
      apply lintegral_congr
      intro t
      rw [norm_sub_rev]
    _ ≤ _ := by
      apply setLIntegral_mono' (hm p' hβ hy)
      rintro _ ⟨t,ht,rfl⟩
      rw [fluxScalarWeight, hy t ht, hf t ht]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hUV t ht) (norm_nonneg _))

end RemovableSingularityLean.IntrinsicFlux
