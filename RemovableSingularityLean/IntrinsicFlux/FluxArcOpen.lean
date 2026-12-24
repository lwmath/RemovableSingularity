/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArc

/-!
# Covering regular portions of the interface by arcs

§5. Shrink the parameter interval to keep the curve regular
and its image in the nonvertex part. Continuity of the local inverse
then gives an ambient open neighborhood covered by the same arc.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

variable {S : Set E3} {s : E3 → ℝ} {x : E3} {C : Set (E3 → ℝ)}

theorem flux_arc_open (harc : ∃ γ : ℝ → E3, γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ContDiffAt ℝ 2 (s ∘ γ) 0 ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t)) ∧
      ∃ z : E3 → ℝ, Continuous z ∧ z x = 0 ∧ (∀ᶠ t in 𝓝 0, z (γ t) = t) ∧
        ∀ᶠ y in 𝓝[fluxInterface S s] x, γ (z y) = y) :
    ∃ (U : Set E3) (γ : ℝ → E3), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ fluxInterface S s ∩ U, ∃ t, γ t = y ∧
        ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0 ∧ ContDiffAt ℝ 2 (s ∘ γ) t ∧
        ∀ᶠ u in 𝓝 t, γ u ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ u) := by
  obtain ⟨γ,_,hc,hd,hs,hm,z,hz,hz0,_,hinv⟩ := harc
  have hd' : ContinuousAt (deriv γ) 0 :=
    (hc.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0 ∧
      ContDiffAt ℝ 2 (s ∘ γ) t ∧
      ∀ᶠ u in 𝓝 t, γ u ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ u) := by
    exact (hc.eventually (by simp)).and
      ((hd'.eventually_ne hd).and
        ((hs.eventually (by simp)).and (eventually_eventually_nhds.mpr hm)))
  have ht' : Tendsto z (𝓝 x) (𝓝 0) := hz0 ▸ hz.tendsto x
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp
    ((ht'.eventually ht).and (eventually_nhdsWithin_iff.mp hinv))
  exact ⟨U,γ,ho,hx,fun y hy => ⟨z y,(hU hy.2).2 hy.1,(hU hy.2).1⟩⟩

end RemovableSingularityLean.IntrinsicFlux
