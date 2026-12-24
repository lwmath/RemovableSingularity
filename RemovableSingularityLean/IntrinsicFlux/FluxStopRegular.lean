/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAnglePair
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Regularity of a stopping time at a double arrival

§5. The angle of one arriving ray parametrizes
the tie arc near the given point. Its local inverse recovers the arc
parameter of each nearby endpoint. The shifted radius along the arc
then gives the stopping time.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology OneSidedCurvature

local notation "Q" => ℝ × ℝ

private theorem flux_stop_inverse {α w : ℝ → ℝ} {θ : ℝ}
    (h₀ : α 0 = θ) (hα : ContDiffAt ℝ 1 α 0) (hne : deriv α 0 ≠ 0)
    (hw : ContinuousAt w θ) (hw₀ : w θ = 0) (he : ∀ᶠ φ in 𝓝 θ, α (w φ) = φ) :
    ContDiffAt ℝ 1 w θ ∧ HasDerivAt w (deriv α 0)⁻¹ θ := by
  have hd := (hα.differentiableAt one_ne_zero).hasDerivAt
  have hd' := hd.hasFDerivAt_equiv hne
  let R := hα.localInverse hd' one_ne_zero
  have hR : ContDiffAt ℝ 1 R θ := h₀ ▸ hα.to_localInverse hd' one_ne_zero
  have hleft : ∀ᶠ u in 𝓝 0, R (α u) = u :=
    (hα.hasStrictFDerivAt hd' one_ne_zero).eventually_left_inverse
  have hw' : Tendsto w (𝓝 θ) (𝓝 0) := hw₀ ▸ hw.tendsto
  refine ⟨hR.congr_of_eventuallyEq ?_,HasDerivAt.of_local_left_inverse hw ?_ hne he⟩
  · filter_upwards [hw'.eventually hleft,he] with φ hφ hφ'
    exact hφ.symm.trans (congrArg R hφ')
  · rw [hw₀]
    exact hd

theorem flux_stop_regular {S : Set E3} {s : E3 → ℝ} {A : Q → E3 × E3} {T : ℝ → ℝ}
    {θ d l : ℝ} {G : E3 → Q} {γ : ℝ → E3} {z : E3 → ℝ}
    (hA : MassFlowOn S A (Ioo 0 (2*d))) (ht : T θ ∈ Ioo 0 (2*d)) (hc : ContinuousAt T θ) :
    let y := fun φ => (A (T φ,φ)).1
    (∀ᶠ φ in 𝓝 θ, y φ ∈ fluxInterface S s ∧ s (y φ) = l + T φ ∧ G (y φ) = (T φ,φ)) →
    γ 0 = y θ → ContDiffAt ℝ 2 γ 0 → ContDiffAt ℝ 2 (s ∘ γ) 0 →
    Continuous z → z (y θ) = 0 → (∀ᶠ x in 𝓝[fluxInterface S s] (y θ), γ (z x) = x) →
    ContDiffAt ℝ 1 G (γ 0) → deriv (fun u => (G (γ u)).2) 0 ≠ 0 →
    ContDiffAt ℝ 1 T θ ∧ HasDerivAt y ((deriv (fun u => (G (γ u)).2) 0)⁻¹ • deriv γ 0) θ := by
  intro y hnear h₀ hγ hs hz hz₀ hright hG hne
  let w := z ∘ y
  let α := fun u => (G (γ u)).2
  have hy : ContinuousAt y θ :=
    ((hA _ ht θ).2.continuousAt.comp (f := fun φ => (T φ,φ)) (hc.prodMk continuousAt_id)).fst
  have hy' : Tendsto y (𝓝 θ) (𝓝[fluxInterface S s] (y θ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy,hnear.mono fun _ h => h.1⟩
  have hcurve : y =ᶠ[𝓝 θ] γ ∘ w := (hy'.eventually hright).mono fun _ h => h.symm
  have hα : ContDiffAt ℝ 1 α 0 := (hG.comp 0 (hγ.of_le (by decide))).snd
  have hw : ContinuousAt w θ := hz.continuousAt.comp hy
  have hw₀ : w θ = 0 := hz₀
  have hinv : ∀ᶠ φ in 𝓝 θ, α (w φ) = φ := by
    filter_upwards [hcurve,hnear] with φ hφ hh
    exact congrArg (fun x => (G x).2) hφ.symm |>.trans (congrArg Prod.snd hh.2.2)
  have hα₀ : α 0 = θ := (congrArg (fun x => (G x).2) h₀).trans
    (congrArg Prod.snd hnear.self_of_nhds.2.2)
  obtain ⟨hreg,hder⟩ := flux_stop_inverse hα₀ hα hne hw hw₀ hinv
  have hsg : ContDiffAt ℝ 1 (s ∘ γ) (w θ) := by
    rw [hw₀]
    exact hs.of_le (by decide)
  refine ⟨((hsg.comp θ hreg).sub (contDiffAt_const (c := l))).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hcurve,hnear] with φ hφ hh
    change T φ = s ((γ ∘ w) φ) - l
    rw [← hφ,hh.2.1,add_sub_cancel_left]
  have hvel := (hγ.differentiableAt (by decide)).hasDerivAt.scomp_of_eq θ hder hw₀.symm
  exact hvel.congr_of_eventuallyEq hcurve

end RemovableSingularityLean.IntrinsicFlux
