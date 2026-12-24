/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDouble
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Restricting a regular interface arc to the nonzero set of a test

§5. First shrink the parameter neighborhood to
preserve regularity and the left inverse. The right inverse then covers
a neighborhood in the interface. Pulling that neighborhood back gives
an injective parametrization of precisely the selected part of the arc.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology

theorem flux_regular_arc {S : Set E3} {s f : E3 → ℝ} {x : E3} {γ : ℝ → E3} {z : E3 → ℝ}
    (hx : x ∈ fluxInterface S s) (hn : ¬ fluxVertex S s x)
    (h0 : γ 0 = x) (hc : ContDiffAt ℝ 2 γ 0) (hd : deriv γ 0 ≠ 0)
    (hs : ContDiffAt ℝ 2 (s ∘ γ) 0)
    (hm : ∀ᶠ t in 𝓝 0, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t))
    (hz : Continuous z) (hz0 : z x = 0) (hleft : ∀ᶠ t in 𝓝 0, z (γ t) = t)
    (hright : ∀ᶠ y in 𝓝[fluxInterface S s] x, γ (z y) = y)
    (hf : ContinuousOn f S) (hfx : f x ≠ 0) :
    ∃ W : Set E3, IsOpen W ∧ x ∈ W ∧ ∃ I : Set ℝ, IsOpen I ∧ InjOn γ I ∧
      γ '' I = fluxInterface S s ∩ W ∧
      ∀ t ∈ I, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t) ∧ f (γ t) ≠ 0 ∧
        DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧ DifferentiableAt ℝ (s ∘ γ) t ∧
        ∀ᶠ u in 𝓝 t, γ u ∈ S := by
  let M := {y ∈ fluxInterface S s | ¬ fluxVertex S s y}
  have hsub : M ⊆ S := fun _ h => h.1.1
  have htend : Tendsto γ (𝓝 0) (𝓝[M] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0 ▸ hc.continuousAt, hm⟩
  have htest := ((hf.mono hsub x ⟨hx, hn⟩).tendsto.comp htend).eventually_ne hfx
  have hd' : ContinuousAt (deriv γ) 0 :=
    (hc.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have hgood : ∀ᶠ t in 𝓝 0, z (γ t) = t ∧ γ t ∈ M ∧ f (γ t) ≠ 0 ∧
      DifferentiableAt ℝ γ t ∧ deriv γ t ≠ 0 ∧ DifferentiableAt ℝ (s ∘ γ) t := by
    filter_upwards [hleft, hm, htest, hc.eventually (by simp), hd'.eventually_ne hd,
      hs.eventually (by simp)] with t h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄.differentiableAt (by decide), h₅, h₆.differentiableAt (by decide)⟩
  obtain ⟨O, hO, ho, ho₀⟩ := mem_nhds_iff.mp hgood
  have ht : Tendsto z (𝓝 x) (𝓝 0) := hz0 ▸ hz.tendsto x
  obtain ⟨W, hW, hw, hxW⟩ := mem_nhds_iff.mp
    ((ht.eventually (ho.eventually_mem ho₀)).and (eventually_nhdsWithin_iff.mp hright))
  have hγ : ContinuousOn γ O := fun _ h => (hO h).2.2.2.1.continuousAt.continuousWithinAt
  refine ⟨W, hw, hxW, O ∩ γ ⁻¹' W, hγ.isOpen_inter_preimage ho hw, ?_, ?_, ?_⟩
  · intro t ht u hu he
    exact (hO ht.1).1.symm.trans ((congrArg z he).trans (hO hu.1).1)
  · apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(hO ht.1).2.1.1, ht.2⟩
    · rintro y ⟨hy, hyW⟩
      obtain ⟨hzO, he⟩ := hW hyW
      exact ⟨z y, ⟨hzO, mem_preimage.mpr ((he hy).symm ▸ hyW)⟩, he hy⟩
  · intro t ht
    obtain ⟨_, ⟨hi, hv⟩, hf', hγ', hder, hs'⟩ := hO ht.1
    exact ⟨hi, hv, hf', hγ', hder, hs',
      (ho.eventually_mem ht.1).mono fun _ h => hsub (hO h).2.1⟩

end RemovableSingularityLean.IntrinsicFlux
