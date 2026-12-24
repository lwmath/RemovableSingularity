/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicCover
public import RemovableSingularityLean.IntrinsicFlux.FluxRealSigned
import RemovableSingularityLean.IntrinsicFlux.FluxStarComparison
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Both intrinsic flux estimates in real integrals

§5. Fix one moving scale and eliminate
the moving energy. Only the ordinary energy coefficient depends on
the tolerance. Both conclusions use the same centers, ray charts
and stopping times. The positional error retains the absolute scale.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
open RemovalCriteria FiniteGenus
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "Q" => ℝ × ℝ
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

theorem flux_scaled_integrals {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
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
      ∀ σ : ℝ, 0 < σ →
        let Ω := fluxOmega S P d k
        let J₀ := fluxTraceSum (fluxContributing S P V d k) A T₀ (fun y => f y ^ 2 / s y)
        let W₀ := ∫ y in S, fluxOrdinaryEnergy S f y ∂μ
        let x := fluxSurfaceTest G S s f
        IntegrableOn x Ω μ ∧ FluxWeightedTrace S s f (fun y => f y ^ 2 / s y) J₀ ∧ J₀ < ⊤ ∧
        IntegrableOn (fun y => f y^2 / s y) S μ ∧ IntegrableOn (fun y => (f y / s y)^2) S μ ∧
        svAreaFactor * ((l/2) * J₀.toReal) ≤
          (∫ y in Ω, x y ∂μ) + B σ * W₀ + |τ| * C * (∫ y in S, f y ^ 2 / s y ∂μ) +
          σ * (√W₀ * √(∫ y in S, (f y / s y)^2 ∂μ)) := by
  obtain ⟨H,d,k,C,L₀,N₀,hH,hd,hd',hk,hC,hL,hN,B,hB,hcover⟩ :=
    flux_scaled_intrinsic_cover hl hb hh hf hell hr₀
  obtain ⟨D₀,hD,hcomp⟩ := flux_star_comparison hl hb (fun y _ => hh y) hf hell
  let u := (1:ℝ) / 1048576
  have hu : u ∈ Ioc (0:ℝ) (1/4) := by unfold u; constructor <;> norm_num
  refine ⟨H,d,k,C,L₀,N₀,hH,hd,hd',hk,hC,hL,hN,fun σ => (B σ u * (1 + D₀)).toReal,
    fun _ => ENNReal.toReal_nonneg,?_⟩
  intro c τ hc G S V W K₀ L hs hp ho hstat hv hK hkw hL' hlw hm hn
  obtain ⟨P,A,T₀,hsel,hbound,herr,hflux⟩ := hcover c τ hc hs hp ho hstat hv hK hkw hL' hlw hm hn
  refine ⟨P,A,T₀,hsel,hbound,herr,?_⟩
  intro ν hν f htest hmargin σ hσ
  have hm' (p) (hp : p ∈ S) (hn : f p ≠ 0) : closedBall p (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd.1])).trans (hmargin p hp hn)
  have hmass : FluxPatchStationary F S := ⟨c,τ,hc,massStationary.of_open ho hp.1 hstat⟩
  have hw := hcomp hs hmass (hkw.trans inter_subset_right) hd' hsel u ⟨hu.1,le_rfl⟩ htest hm'
  obtain ⟨hi,_,htrace,hj,hraw⟩ := hflux hν htest hmargin σ hσ u hu
  exact ⟨hi,htrace,hj,flux_real_signed hs hsel htest hm' hD (hB σ hσ u hu)
    (mul_nonneg (abs_nonneg τ) hC.le) hσ hw hraw⟩

end RemovableSingularityLean.IntrinsicFlux
