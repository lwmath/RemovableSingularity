/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedCover
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import Mathlib.Tactic.NormNum

/-!
# A common selection for the two intrinsic estimates

§5. Choose the constants before translation
and scaling. On each patch construct one family of cells before choosing the normal, test or tolerance.
The logarithmic radius estimate uses ordinary energy alone.
The signed inequality still retains the moving curvature energy.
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

theorem flux_scaled_intrinsic_cover {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ H d k C L₀ N₀ : ℝ, 0 ≤ H ∧ d ∈ Ioc (0:ℝ) r₀ ∧ d ≤ 1/8 ∧
      k ∈ Ioc (0:ℝ) (1/128) ∧ 0 < C ∧ 0 < L₀ ∧ 0 ≤ N₀ ∧
    ∃ B : ℝ → ℝ → ℝ≥0∞, (∀ σ : ℝ, 0 < σ → ∀ u ∈ Ioc (0:ℝ) (1/4), B σ u < ⊤) ∧
    ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S V W K₀ L : Set E3}, embedded_surface S → proper_in S W → IsOpen W →
      stationary (N := E3) G S W → IsOpen V → IsCompact K₀ → K₀ ⊆ W ∩ ball (0:E3) (1/4) →
      IsCompact L → L ⊆ W → (∀ x ∈ S ∩ V, closedBall x d ⊆ K₀) →
      (∀ p ∈ S ∩ K₀, closedBall p (2*d) ⊆ L) →
      ∃ (P : Set E3) (A : E3 → Q → E3 × E3) (T₀ : E3 → ℝ → ℝ),
      FluxTurnSelection S V K₀ H d k P A T₀ ∧
      let s := fluxRadius S P d k
      let r := fluxAdjustedRadius G S P d k
      (∀ x ∈ S ∩ V, 0 < r x ∧ s x / L₀ ≤ r x ∧ r x ≤ s x * L₀) ∧
      (∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
      let w := fun x => f x ^ 2 * ‖fluxRadiusDefect G S P d k x‖ ^ 2
      (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 →
        DifferentiableWithinAt ℝ (fun y => Real.log (r y)) S x) ∧
      IntegrableOn w S μ ∧ IntegrableOn (fluxOrdinaryEnergy S f) S μ ∧
        (∫ x in S, w x ∂μ) ≤ N₀ * (∫ x in S, fluxOrdinaryEnergy S f x ∂μ)) ∧
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
      ∀ σ : ℝ, 0 < σ → ∀ u ∈ Ioc (0:ℝ) (1/4),
        let Ω := fluxOmega S P d k
        let J₀ := fluxTraceSum (fluxContributing S P V d k) A T₀ (fun y => f y ^ 2 / s y)
        let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
        let W₁ := ∫⁻ y in S, fluxStarEnergy S s f u y ∂μ
        let x := fluxSurfaceTest G S s f
        IntegrableOn x Ω μ ∧ W₁ < ⊤ ∧
        FluxWeightedTrace S s f (fun y => f y ^ 2 / s y) J₀ ∧ J₀ < ⊤ ∧
        E (svAreaFactor * ((l/2) * J₀.toReal) - (∫ y in Ω, x y ∂μ)) ≤
          B σ u * (W₀ + W₁) + E (|τ| * C) * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
          E σ * (W₀ ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) := by
  obtain ⟨ρ,L₀,hρ,_,hL,N,hN,herr⟩ :=
    flux_radius_integral hl hb (fun y _ => hh y) hf hell
  obtain ⟨H,d,k,C,hH,hd,hd',hk,hC,B,hB,hcover⟩ :=
    flux_scaled_signed_cover hl hb hh hf hell (lt_min hr₀ hρ)
  refine ⟨H,d,k,C,L₀,N H d k,hH,⟨hd.1,hd.2.trans (min_le_left _ _)⟩,hd',hk,hC,hL,
    hN H d k,B,hB,?_⟩
  intro c τ hc G S V W K₀ L hs hp ho hstat hv hK hkw hcomp hlw hm hn
  obtain ⟨P,A,T₀,hsel,hflux⟩ := hcover c τ hc hs hp ho hstat hv hK hkw hcomp hlw hm hn
  have he := @herr c τ hc S V W K₀ P H d k A T₀
  obtain ⟨hc,hi⟩ := he hs hp ho (massStationary.of_open ho hp.1 hstat) hd.1
    (hd.2.trans (min_le_right _ _)) hk.1 (hkw.trans inter_subset_right) hsel
  exact ⟨P,A,T₀,hsel,hc,hi,hflux⟩

/-- The unscaled chart is the case of center zero and scale one. -/
theorem flux_intrinsic_cover {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ H d k C L₀ N₀ : ℝ, 0 ≤ H ∧ d ∈ Ioc (0:ℝ) r₀ ∧ d ≤ 1/8 ∧
      k ∈ Ioc (0:ℝ) (1/128) ∧ 0 < C ∧ 0 < L₀ ∧ 0 ≤ N₀ ∧
    ∃ B : ℝ → ℝ → ℝ≥0∞, (∀ σ : ℝ, 0 < σ → ∀ u ∈ Ioc (0:ℝ) (1/4), B σ u < ⊤) ∧
    ∀ {S V W K₀ L : Set E3}, embedded_surface S → proper_in S W → IsOpen W →
      stationary (N := E3) F S W → IsOpen V → IsCompact K₀ → K₀ ⊆ W ∩ ball (0:E3) (1/4) →
      IsCompact L → L ⊆ W → (∀ x ∈ S ∩ V, closedBall x d ⊆ K₀) →
      (∀ p ∈ S ∩ K₀, closedBall p (2*d) ⊆ L) →
      ∃ (P : Set E3) (A : E3 → Q → E3 × E3) (T₀ : E3 → ℝ → ℝ),
      FluxTurnSelection S V K₀ H d k P A T₀ ∧
      let s := fluxRadius S P d k
      let r := fluxAdjustedRadius F S P d k
      (∀ x ∈ S ∩ V, 0 < r x ∧ s x / L₀ ≤ r x ∧ r x ≤ s x * L₀) ∧
      (∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
      let w := fun x => f x ^ 2 * ‖fluxRadiusDefect F S P d k x‖ ^ 2
      (∀ᵐ x ∂(surfaceMeasure E3).restrict S, f x ≠ 0 →
        DifferentiableWithinAt ℝ (fun y => Real.log (r y)) S x) ∧
      IntegrableOn w S μ ∧ IntegrableOn (fluxOrdinaryEnergy S f) S μ ∧
        (∫ x in S, w x ∂μ) ≤ N₀ * (∫ x in S, fluxOrdinaryEnergy S f x ∂μ)) ∧
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
      ∀ σ : ℝ, 0 < σ → ∀ u ∈ Ioc (0:ℝ) (1/4),
        let Ω := fluxOmega S P d k
        let J₀ := fluxTraceSum (fluxContributing S P V d k) A T₀ (fun y => f y ^ 2 / s y)
        let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
        let W₁ := ∫⁻ y in S, fluxStarEnergy S s f u y ∂μ
        let x := fluxSurfaceTest F S s f
        IntegrableOn x Ω μ ∧ W₁ < ⊤ ∧
        FluxWeightedTrace S s f (fun y => f y ^ 2 / s y) J₀ ∧ J₀ < ⊤ ∧
        E (svAreaFactor * ((l/2) * J₀.toReal) - (∫ y in Ω, x y ∂μ)) ≤
          B σ u * (W₀ + W₁) + E C * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
          E σ * (W₀ ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) := by
  obtain ⟨H,d,k,C,L,N,hH,hd,hd',hk,hC,hL,hN,B,hB,h⟩ :=
    flux_scaled_intrinsic_cover hl hb hh hf hell hr₀
  refine ⟨H,d,k,C,L,N,hH,hd,hd',hk,hC,hL,hN,B,hB,?_⟩
  have hfix := @h (0:E3) 1 (by norm_num)
  simp only [one_smul,zero_add,abs_one,one_mul] at hfix
  exact @hfix

end RemovableSingularityLean.IntrinsicFlux
