/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRegular
public import RemovableSingularityLean.IntrinsicFlux.FluxCenters
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Polar derivatives along a regular interface arc

§5. A local inverse of the position map recovers every
tangent velocity. Along a tie arc the time in either chart plus its
center offset is a smooth upper support for the shifted minimum.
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

theorem flux_lift_tangent {S : Set E3} {X : Q → E3} {G : E3 → Q} {q : Q} {v : E3}
    (hX : DifferentiableAt ℝ X q) (hG : DifferentiableAt ℝ G (X q))
    (h0 : G (X q) = q) (hi : ∀ᶠ y in 𝓝[S] (X q), X (G y) = y)
    (hv : MassTangent S (X q) v) :
    fderiv ℝ X q (fderiv ℝ G (X q) v) = v := by
  obtain ⟨β,t,ht,hd,hm⟩ := hv
  have hc : Tendsto β (𝓝 t) (𝓝[S] (X q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht ▸ hd.continuousAt,hm⟩
  have hg := hG.hasFDerivAt.comp_hasDerivAt_of_eq t hd ht.symm
  have hb := hX.hasFDerivAt.comp_hasDerivAt_of_eq t hg
    (show q = (G ∘ β) t by rw [Function.comp_apply,ht,h0])
  have he : β =ᶠ[𝓝 t] X ∘ G ∘ β := (hc.eventually hi).mono fun _ h => h.symm
  exact (hb.congr_of_eventuallyEq he).unique hd

theorem flux_lift_deriv {S : Set E3} {X : Q → E3} {G : E3 → Q} {q : Q}
    {s : E3 → ℝ} {γ : ℝ → E3} {t l : ℝ}
    (hX : DifferentiableAt ℝ X q) (hG : DifferentiableAt ℝ G (X q))
    (h0 : G (X q) = q) (hi : ∀ᶠ y in 𝓝[S] (X q), X (G y) = y)
    (hmin : ∀ᶠ y in 𝓝[S] (X q), s y ≤ l + (G y).1) (he : s (X q) = l + q.1)
    (ht : γ t = X q) (hg : DifferentiableAt ℝ γ t) (hs : DifferentiableAt ℝ (s ∘ γ) t)
    (hm : ∀ᶠ r in 𝓝 t, γ r ∈ S) :
    let w := fderiv ℝ G (X q) (deriv γ t)
    fderiv ℝ X q w = deriv γ t ∧
      HasDerivAt (fun r => (G (γ r)).2) w.2 t ∧ w.1 = deriv (s ∘ γ) t := by
  intro w
  have hc : Tendsto γ (𝓝 t) (𝓝[S] (X q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht ▸ hg.continuousAt,hm⟩
  have hd : HasDerivAt (G ∘ γ) w t := hG.hasFDerivAt.comp_hasDerivAt_of_eq t hg.hasDerivAt ht.symm
  refine ⟨flux_lift_tangent hX hG h0 hi ⟨γ,t,ht,hg.hasDerivAt,hm⟩,hd.snd,?_⟩
  have hloc : IsLocalMin (fun r => l + (G (γ r)).1 - (s ∘ γ) r) t := by
    filter_upwards [hc.eventually hmin] with r hr
    simp only [Function.comp_apply,ht,h0,he,sub_self]
    exact sub_nonneg.mpr hr
  have ht' : HasDerivAt (fun r => (G (γ r)).1) w.1 t := hd.fst
  exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero ((ht'.const_add l).sub hs.hasDerivAt))

theorem flux_time_support {S P : Set E3} {p x : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    {G : E3 → Q}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, (A (0,θ)).1 = p)
    (hi : ∀ᶠ y in 𝓝[S] x, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y) :
    ∀ᶠ y in 𝓝[S] x, fluxRadius S P d k y ≤ k * R S d p / 20 + (G y).1 := by
  filter_upwards [hi] with y h
  obtain ⟨ht,he⟩ := h
  have hh := mass_unit_distance (γ := fun t => (A (t,(G y).2)).1)
    (V := fun t => (A (t,(G y).2)).2) ht.1.le
    (fun t h => (hA t ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt ht.2⟩ (G y).2).1)
  rw [h0,Prod.mk.eta,he] at hh
  have hpos := mul_pos hk (cappedRadius_pos hs hd (hPS hp))
  have hle : fluxEnvelope S P d k y ≤ E (k * R S d p / 20 + (G y).1) := by
    rw [ENNReal.ofReal_add (by positivity) ht.1.le]
    exact (iInf₂_le p hp).trans (add_le_add_right hh _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg (by positivity) ht.1.le))

end RemovableSingularityLean.IntrinsicFlux
