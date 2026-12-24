/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentTrace
public import RemovableSingularityLean.IntrinsicFlux.FluxScaledIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two tests on one family of cells

§7. Use the radius inequality on f and
the flux inequality on f√b. The trace on the left is the trace of f,
including the area normalization of the ray coordinates. The local
Lipschitz and buffer conditions refer to the rescaled window.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
open RemovalCriteria FiniteGenus
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

theorem band_moment_flux {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ H d k C L₀ N₀ : ℝ, 0 ≤ H ∧ d ∈ Ioc (0:ℝ) r₀ ∧ d ≤ 1/8 ∧
      k ∈ Ioc (0:ℝ) (1/128) ∧ 0 < C ∧ 0 < L₀ ∧ 0 ≤ N₀ ∧
    ∃ B : ℝ → ℝ, (∀ σ : ℝ, 0 ≤ B σ) ∧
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
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
      ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
      (∀ x, 0 ≤ x → φ x = 1) → ∀ {η : ℝ}, 0 < η → ∀ t : ℝ,
      let b := fun y => bandMomentSlope φ η t (s y)
      let g := fun y => f y * √(b y)
      LocallyLipschitzOn S g → ∀ σ : ℝ, 0 < σ →
        let Ω := fluxOmega S P d k
        let J₀ := fluxTraceSum (fluxContributing S P V d k) A T₀ (fun y => f y ^ 2 / s y)
        let W₀ := ∫ y in S, fluxOrdinaryEnergy S g y ∂μ
        let x := fluxSurfaceTest G S s g
        let w := fun y => f y ^ 2 * ‖fluxRadiusDefect G S P d k y‖ ^ 2
        (∀ᵐ y ∂(surfaceMeasure E3).restrict S, f y ≠ 0 →
          DifferentiableWithinAt ℝ (fun z => Real.log (r z)) S y) ∧
        IntegrableOn w S μ ∧ IntegrableOn (fluxOrdinaryEnergy S f) S μ ∧
        (∫⁻ y in S, E (b y ^ 2 * w y) ∂μ) ≤
          E (η^2 * (N₀ * (∫ y in S, fluxOrdinaryEnergy S f y ∂μ))) ∧
        IntegrableOn x Ω μ ∧ FluxWeightedTrace S s f (fun y => f y ^ 2 / s y) J₀ ∧ J₀ < ⊤ ∧
        IntegrableOn (fluxOrdinaryEnergy S g) S μ ∧
        IntegrableOn (fun y => g y^2 / s y) S μ ∧ IntegrableOn (fun y => (g y / s y)^2) S μ ∧
        svAreaFactor * ((l/2) * (η/2 * J₀.toReal)) ≤
          (∫ y in Ω, x y ∂μ) + B σ * W₀ + |τ| * C * (∫ y in S, g y ^ 2 / s y ∂μ) +
          σ * (√W₀ * √(∫ y in S, (g y / s y)^2 ∂μ)) := by
  obtain ⟨H,d,k,C,L₀,N₀,hH,hd,hd',hk,hC,hL,hN,B,hB,hcover⟩ :=
    flux_scaled_integrals hl hb hh hf hell hr₀
  refine ⟨H,d,k,C,L₀,N₀,hH,hd,hd',hk,hC,hL,hN,B,hB,?_⟩
  intro c τ hc G S V W K₀ L hs hp ho hstat hv hK hkw hL' hlw hm hn
  obtain ⟨P,A,T₀,hsel,hbound,herr,hflux⟩ := hcover c τ hc hs hp ho hstat hv hK hkw hL' hlw hm hn
  refine ⟨P,A,T₀,hsel,hbound,?_⟩
  intro ν hν f htest hmargin φ hφ hmon hlow hhigh η hη t b g hg σ hσ Ω J₀ W₀ x w
  have hm' (p) (hp : p ∈ S) (hn : f p ≠ 0) : closedBall p (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd.1])).trans (hmargin p hp hn)
  have hnz (p) (hp : g p ≠ 0) : f p ≠ 0 := left_ne_zero_of_mul hp
  obtain ⟨hdiff,hi,he,hdef⟩ := herr htest hm'
  have heg := (herr hg (fun p h₁ h₂ => hm' p h₁ (hnz p h₂))).2.2.1
  obtain ⟨_,htrace,hfin,_⟩ := hflux hν htest hmargin σ hσ
  obtain ⟨hx,_,hfin',hi₁,hi₂,hbound'⟩ :=
    hflux hν hg (fun p h₁ h₂ => hmargin p h₁ (hnz p h₂)) σ hσ
  refine ⟨hdiff,hi,he,?_,hx,htrace,hfin,heg,hi₁,hi₂,?_⟩
  · have hnw : 0 ≤ᵐ[(surfaceMeasure E3).restrict S] w := ae_of_all _ fun _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h₀ : (∫⁻ y in S, E (w y) ∂μ) ≤ E (N₀ * (∫ y in S, fluxOrdinaryEnergy S f y ∂μ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnw]
      exact ENNReal.ofReal_le_ofReal hdef
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    refine le_trans ?_ (mul_le_mul_right h₀ (E (η^2)))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have hb' : η/2 ≤ b y ∧ b y ≤ η := band_moment_slope hφ hmon hlow hhigh hη _ _
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ((half_pos hη).le.trans hb'.1) hb'.2 2)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  · have hJ := ENNReal.toReal_mono hfin'.ne
      (band_moment_trace hφ hmon hlow hhigh hη t
        (s := fluxRadius S P d k) (fun _ => ENNReal.toReal_nonneg)
        f (fluxContributing S P V d k) A T₀)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (half_pos hη).le] at hJ
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ
      (half_pos hl).le) svAreaFactor_pos.le).trans hbound'

end RemovableSingularityLean.Weights
