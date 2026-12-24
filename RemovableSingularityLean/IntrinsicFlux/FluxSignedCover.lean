/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScaledSigned
import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import Mathlib.Tactic.Choose

/-!
# The signed flux with the centers and cells constructed

§5. Fix the cap and separation parameter
before choosing the translation, signed scale or stationary surface. The same covering serves every smoothing tolerance,
moving radius fraction and test. The moving curvature energy
still needs the local comparison.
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

theorem flux_scaled_signed_cover {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ H d k C : ℝ, 0 ≤ H ∧ d ∈ Ioc (0:ℝ) r₀ ∧ d ≤ 1/8 ∧
      k ∈ Ioc (0:ℝ) (1/128) ∧ 0 < C ∧
    ∃ B : ℝ → ℝ → ℝ≥0∞, (∀ σ : ℝ, 0 < σ → ∀ u ∈ Ioc (0:ℝ) (1/4), B σ u < ⊤) ∧
    ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S V W K₀ L : Set E3}, embedded_surface S → proper_in S W → IsOpen W →
      stationary (N := E3) G S W → IsOpen V → IsCompact K₀ → K₀ ⊆ W ∩ ball (0:E3) (1/4) →
      IsCompact L → L ⊆ W → (∀ x ∈ S ∩ V, closedBall x d ⊆ K₀) →
      (∀ p ∈ S ∩ K₀, closedBall p (2*d) ⊆ L) →
      ∃ (P : Set E3) (A : E3 → Q → E3 × E3) (T₀ : E3 → ℝ → ℝ),
      FluxTurnSelection S V K₀ H d k P A T₀ ∧
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
      ∀ σ : ℝ, 0 < σ → ∀ u ∈ Ioc (0:ℝ) (1/4),
        let s := fluxRadius S P d k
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
  obtain ⟨ρ,C,hρ,hρ',hC,hflux⟩ := flux_scaled_signed hl hb hh hf hell
  obtain ⟨H,r,k,hH,hr,_,hk,hk',hcover⟩ := flux_patch_turn_sum hl hb (fun y _ => hh y) hf hell
  let d := min r₀ (min ρ r)
  have hd : 0 < d := lt_min hr₀ (lt_min hρ hr)
  have hd' : d ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : d ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hfixed := fun (σ : ℝ) (hσ : 0 < σ) u (hu : u ∈ Ioc (0:ℝ) (1/4)) => hflux σ hσ u hu H d k
  choose! B hB hest using hfixed
  refine ⟨H,d,k,C,hH,⟨hd,min_le_left _ _⟩,hd'.trans hρ',⟨hk,hk'⟩,hC,B,hB,?_⟩
  intro c τ hc G S V W K₀ L hs hp ho hstat hv hK hkw hL hlw hm hn
  obtain ⟨P,A,T₀,hsel⟩ := hcover hk le_rfl hs
    ⟨c,τ,hc,massStationary.of_open ho hp.1 hstat⟩ hp ho hv
    hK hkw hL hlw hd hdr hm hn
  refine ⟨P,A,T₀,hsel,?_⟩
  intro ν hν f htest hmargin σ hσ u hu
  exact @hest σ hσ u hu c τ hc S V W K₀ P A T₀ hs hp ho hstat
    (hkw.trans inter_subset_right) hk hd hd' hsel ν hν f htest hmargin

/-- The unscaled chart is the case of center zero and scale one. -/
theorem flux_signed_cover {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ H d k C : ℝ, 0 ≤ H ∧ d ∈ Ioc (0:ℝ) r₀ ∧ d ≤ 1/8 ∧
      k ∈ Ioc (0:ℝ) (1/128) ∧ 0 < C ∧
    ∃ B : ℝ → ℝ → ℝ≥0∞, (∀ σ : ℝ, 0 < σ → ∀ u ∈ Ioc (0:ℝ) (1/4), B σ u < ⊤) ∧
    ∀ {S V W K₀ L : Set E3}, embedded_surface S → proper_in S W → IsOpen W →
      stationary (N := E3) F S W → IsOpen V → IsCompact K₀ → K₀ ⊆ W ∩ ball (0:E3) (1/4) →
      IsCompact L → L ⊆ W → (∀ x ∈ S ∩ V, closedBall x d ⊆ K₀) →
      (∀ p ∈ S ∩ K₀, closedBall p (2*d) ⊆ L) →
      ∃ (P : Set E3) (A : E3 → Q → E3 × E3) (T₀ : E3 → ℝ → ℝ),
      FluxTurnSelection S V K₀ H d k P A T₀ ∧
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
      ∀ σ : ℝ, 0 < σ → ∀ u ∈ Ioc (0:ℝ) (1/4),
        let s := fluxRadius S P d k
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
  obtain ⟨H,d,k,C,hH,hd,hd',hk,hC,B,hB,h⟩ := flux_scaled_signed_cover hl hb hh hf hell hr₀
  refine ⟨H,d,k,C,hH,hd,hd',hk,hC,B,hB,?_⟩
  have hfix := @h (0:E3) 1 (by norm_num)
  simp only [one_smul,zero_add,abs_one,one_mul] at hfix
  exact @hfix

end RemovableSingularityLean.IntrinsicFlux
