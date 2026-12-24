/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
import RemovableSingularityLean.IntrinsicFlux.FluxInterfaceCenter
import RemovableSingularityLean.IntrinsicFlux.FluxIncomingSpeed
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Incoming velocities along the terminal curve

§5. Each incoming velocity gives the derivative of the
radius along a regular terminal arc. On this curve the radius differs
from the stopping time by the constant shift of the chosen center.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology OneSidedCurvature
open scoped Real RealInnerProductSpace

local notation "Q" => ℝ × ℝ

theorem flux_tie_speed {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let τ := fluxClosedStop (T p)
    let y := fun θ => (A p (τ θ,θ)).1
    let s := fluxRadius S P d k
    ∀ θ ∈ Ioo (-π) π, ¬ fluxVertex S s (y θ) →
      ∀ c ∈ fluxIncoming S s (y θ), ⟪c,deriv y θ⟫ = deriv τ θ := by
  intro τ y s θ hθ hn c hc
  obtain ⟨_,_,_,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel hp
  obtain ⟨_,_,_,_,_,_,_,hreg⟩ := flux_turn_lipschitz hs hproper ho hd hk hsel hp
  obtain ⟨hτ,hy,_⟩ := hreg θ hθ hn
  obtain ⟨_,hPK,_,hsep,_,_,_,_,hmin,_⟩ := hsel
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  have hi := (ht θ (Ioo_subset_Icc_self hθ)).2.2.2.1
  obtain ⟨C,hC,_,_,ha,hm⟩ := hmin (y θ) ⟨hi.1.1,hi.2⟩
    (flux_interface_not_center hs hPS hd hk hsep hi.1)
  let γ := fun t => y (θ + t)
  have h₀ : γ 0 = y θ := congrArg y (add_zero θ)
  have hγ : HasDerivAt γ (deriv y θ) 0 :=
    HasDerivAt.comp_const_add θ 0 (by rw [add_zero]; exact (hy.differentiableAt one_ne_zero).hasDerivAt)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), θ + t ∈ Icc (-π) π := by
    have h : ContinuousAt (fun t => θ + t) (0 : ℝ) := continuousAt_const.add continuousAt_id
    exact h.eventually (by simp only [add_zero]; exact Icc_mem_nhds hθ.1 hθ.2)
  have hS : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S :=
    hnear.mono fun _ h => (ht _ h).2.2.2.1.1.1
  have hτ' : HasDerivAt (fun t => τ (θ + t)) (deriv τ θ) 0 :=
    HasDerivAt.comp_const_add θ 0 (by rw [add_zero]; exact (hτ.differentiableAt one_ne_zero).hasDerivAt)
  have hr : HasDerivAt (s ∘ γ) (deriv τ θ) 0 :=
    (hτ'.const_add (k * cappedRadius S d p / 20)).congr_of_eventuallyEq
      (hnear.mono fun _ h => (ht _ h).2.2.1)
  have h := (flux_incoming_speed hs hd hk hPS hC ha hm hc h₀
    hγ.differentiableAt hr.differentiableAt hS).2.2
  rwa [hγ.deriv,hr.deriv] at h

end RemovableSingularityLean.IntrinsicFlux
