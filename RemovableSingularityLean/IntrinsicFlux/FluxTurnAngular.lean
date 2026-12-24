/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnControl
import RemovableSingularityLean.IntrinsicFlux.FluxAngularCost
import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
import RemovableSingularityLean.IntrinsicFlux.FluxLevelDisintegration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The angular bound with the moving curvature energy

§5. The coefficient is chosen
before the integrand, surface, covering, normal and test. Both
the ordinary and moving supremum energies are retained. The
comparison between these energies is a separate local estimate.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_turn_angular {ρ l : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (hl' : l ≤ 1)
    {u ε₀ : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/4)) (hε₀ : 0 < ε₀)
    (H d k m L₀' : ℝ) :
    ∃ N : ℝ≥0∞, N < ⊤ ∧
    ∀ (G : E3 × E3 → ℝ) (W' : Set E3),
      IsOpen W' →
      (∀ y z : E3, ∀ t : ℝ, G (y, t • z) = |t| * G (y, z)) →
      (∀ y ∈ W', ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 G (y, z)) →
      (∀ y ∈ W', ∀ n : E3, ‖n‖ = 1 →
        (l ≤ G (y, n) ∧ G (y, n) ≤ l⁻¹) ∧
        mixed_derivatives_bounded (N := E3) (fun u v => G (u, v)) y n l⁻¹ ∧
        ∀ w : E3, ⟪n, w⟫ = 0 →
          l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => G (y, z))) n w w) →
    ∀ {S U V K P Ω : Set E3} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      stationary (fun y v => G (y,v)) S Ω →
      (∀ p ∈ S ∩ closedBall (0:E3) (1/2), Ω ∈ 𝓝 p ∧ ball p (2*ρ) ⊆ W') →
      embedded_surface S → proper_in S U → IsOpen U →
      0 < d → d ≤ 1/8 → 0 < k → K ⊆ ball (0 : E3) (1/4) →
      FluxTurnSelection S V K H d k P A T →
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {G₀ : ℝ}, 0 ≤ G₀ → G₀ * (2*d)^2 ≤ 1/8 →
      (∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G₀) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
      (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
      ∀ {β : E3 × E3 → Cov}, 0 ≤ L₀' → ContDiff ℝ ∞ β →
      (∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖D β p‖ ≤ L₀') →
      0 ≤ m → (∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ m) →
      let s := fluxRadius S P d k
      let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
      let J₀ := fluxTraceSum (fluxContributing S P V d k) A T (fun x => f x ^ 2 / s x)
      let W := ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3
      let W₁ := ∫⁻ x in S, fluxStarEnergy S s f u x ∂surfaceMeasure E3
      Integrable (fluxSurfaceTurn S ν β s f) μ ∧
        E |∫ x, fluxSurfaceTurn S ν β s f x ∂μ| ≤ N * (W + W₁) + E ε₀ * J₀ := by
  obtain ⟨δ₀,C,hδ₀,_,hcontrol⟩ := flux_turn_control hρ hl hl'
  let δ := min δ₀ (u/24)
  have hδ : δ ∈ Ioc (0:ℝ) δ₀ :=
    ⟨lt_min hδ₀.1 (div_pos hu.1 (by norm_num)),min_le_left _ _⟩
  have hδu : 24*δ ≤ u := by unfold δ; linarith only [min_le_right δ₀ (u/24)]
  let c₁ := (min (min (1/32) (1/32)) (δ^2/185))^2
  let b₁ := min c₁ δ / 3
  obtain ⟨η,hη,N,hN,hcost⟩ := flux_angular_cost hδ.1 hε₀ b₁ C H d k m L₀'
  refine ⟨N,hN,?_⟩
  intro G W' hv hhom hreg hell S U V K P Ω A T hstat hmarg hs hproper ho hd hd' hk hK hsel
    ν hν G₀ hG hsmall hGauss f hlip hf β hL hβ hD hm hval s μ J₀ W W₁
  obtain ⟨ε,a,hcharts⟩ := flux_level_disintegration hs hproper ho hd hd' hk hK hsel
    hG hsmall hGauss hν
  obtain ⟨b,c,L,g,ha⟩ := flux_level_arcs hs hproper ho hd hk hsel hcharts
  obtain ⟨hi,h⟩ := hcontrol hu hδ hδu hη H d k m L₀' G W' hv hhom hreg hell
    hstat hmarg hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hlip hf hL hβ hD hm hval
  exact ⟨hi,h.trans (hcost W W₁ J₀)⟩

end RemovableSingularityLean.IntrinsicFlux
