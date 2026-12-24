/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScaledAngular
public import RemovableSingularityLean.IntrinsicFlux.FluxScaledSurface
import RemovableSingularityLean.IntrinsicFlux.FluxStarFinite
import RemovableSingularityLean.IntrinsicFlux.FluxCollect
import RemovableSingularityLean.IntrinsicFlux.FluxAbsorbTurn
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Positivity

/-!
# The signed radial flux after absorbing the angular term

§5. Spend a quarter of the lower
ellipticity bound on the interface term and another quarter on
the angular integral. The resulting signed test has no angular
term. The moving curvature energy is still explicit.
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

theorem flux_scaled_signed {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < C ∧ ∀ σ : ℝ, 0 < σ →
    ∀ u ∈ Ioc (0:ℝ) (1/4), ∀ H d k : ℝ, ∃ C₀ : ℝ≥0∞, C₀ < ⊤ ∧
      ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let F' := fun y : E3 => F (c + τ • y)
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
        let x := fluxSurfaceTest F' S s f
        IntegrableOn x Ω μ ∧ W₁ < ⊤ ∧
        FluxWeightedTrace S s f (fun y => f y ^ 2 / s y) J₀ ∧ J₀ < ⊤ ∧
        E (svAreaFactor * ((l/2) * J₀.toReal) - (∫ y in Ω, x y ∂μ)) ≤
          C₀ * (W₀ + W₁) + E (|τ| * C) * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
          E σ * (W₀ ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) := by
  obtain ⟨r,C,M,N,_,hr,hr',hC,hM,hsurf⟩ :=
    flux_scaled_surface hl hb (fun y _ => hh y) hf hell
  obtain ⟨r',hr₁,_,hang⟩ := flux_scaled_angular hl hb hh hf hell
  refine ⟨min r r',C,lt_min hr hr₁,(min_le_left _ _).trans hr',hC,?_⟩
  intro σ hσ u hu H d k
  obtain ⟨β₀,L,hL,hβ⟩ := hsurf σ hσ
  obtain ⟨D₁,hD₁,hturn⟩ := hang u hu H d k M L
  let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
  let C₀ := E N*D₀ + E N*D₀ + (E (4*L+M) + E M*D₀) + E (2*(π*M)) +
    E ((2*(π*M))^2 / (4*(l/4))) * E (4/(u/4)) + E ((π*M)*(k/5))*D₀ + D₁
  refine ⟨C₀,by unfold C₀ D₀; finiteness,?_⟩
  intro c τ hτ F' S V W K₀ P A T₀ hs hp ho hstat hK hk hd hρ hsel ν hν f htest hm
    s Ω J₀ W₀ W₁ x
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hρ
  obtain ⟨hreg,hsize,hbase⟩ := hβ c τ hτ
  have hm' (p) (hp : p ∈ S) (hn : f p ≠ 0) : closedBall p (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hm p hp hn)
  have hmass : massStationary F' S := massStationary.of_open ho hp.1 hstat
  obtain ⟨hi,_,htrace,hj,hraw⟩ := hbase hs hp ho hmass hK hk hd hd₁ hsel hν htest hm'
  have hz := hturn c τ hτ hM.le hL.le hreg (fun p h => (hsize p h).2)
    hs hp ho hstat hK hk hd hd₂ hsel hν htest hm
  refine ⟨hi,(flux_star_energy_finite hs hsel hu htest hm').2,htrace,hj,?_⟩
  have hra := hraw u hu (l/4) (by positivity)
  have h := flux_absorb_turn hl hj hra hz
  rw [← mul_assoc (E ((2*(π*M))^2 / (4*(l/4)))) (E (4/(u/4)))] at h
  exact h.trans flux_collect

end RemovableSingularityLean.IntrinsicFlux
