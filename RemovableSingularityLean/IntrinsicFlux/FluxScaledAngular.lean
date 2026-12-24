/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAngularTolerance
import Mathlib.Tactic.Positivity

/-!
# Angular control at every translated scale

§5. Reserve a quarter of the
ellipticity contribution for the angular term.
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
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))
local notation "μ" => surfaceMeasure E3

theorem flux_scaled_angular {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ ∀ u ∈ Ioc (0:ℝ) (1/4), ∀ H d k M L : ℝ,
      ∃ N : ℝ≥0∞, N < ⊤ ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let F' := fun y : E3 => F (c + τ • y)
      ∀ {β : E3 × E3 → Cov}, 0 ≤ M → 0 ≤ L → ContDiff ℝ ∞ β →
      (∀ p ∈ T, ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ L) →
      ∀ {S V W K₀ P : Set E3} {A : E3 → Q → E3 × E3} {T₀ : E3 → ℝ → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → stationary (N := E3) F' S W →
      K₀ ⊆ ball (0 : E3) (1 / 4) → 0 < k → 0 < d → d ≤ ρ →
      FluxTurnSelection S V K₀ H d k P A T₀ →
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
        let s := fluxRadius S P d k
        let Ω := fluxOmega S P d k
        let J₀ := fluxTraceSum (fluxContributing S P V d k) A T₀ (fun y => f y ^ 2 / s y)
        let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
        let W₁ := ∫⁻ y in S, fluxStarEnergy S s f u y ∂μ
        E |∫ y in Ω, fluxSurfaceTurn S ν β s f y ∂μ| ≤
          N * (W₀ + W₁) + E (svAreaFactor*l/4)*J₀ := by
  obtain ⟨ρ,hρ,hρ',ht⟩ := flux_angular_tolerance hl hb hh hf hell
  refine ⟨ρ,hρ,hρ',?_⟩
  intro u hu H d k M L
  have hε : 0 < svAreaFactor*l/4 := div_pos (mul_pos svAreaFactor_pos hl) (by norm_num)
  obtain ⟨N,hN,h⟩ := ht u hu _ hε H d k M L
  refine ⟨N,hN,?_⟩
  intro c τ hτ F' β hM hL hβ hval S V W K₀ P A T₀ hs hp ho hstat hK hk hd hρ₀ hsel
    ν hν f htest hm
  exact (h c τ hτ hM hL hβ hval hs hp ho hstat hK hk hd hρ₀ hsel hν htest hm).2

end RemovableSingularityLean.IntrinsicFlux
