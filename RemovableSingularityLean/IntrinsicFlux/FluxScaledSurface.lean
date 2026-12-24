/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSurfacePull
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedChange
public import RemovableSingularityLean.IntrinsicFlux.FluxScaledDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Surface form of the flux bound up to the turning integral

§5. The two signed terms
are now genuine surface integrals. The finite angular trace agrees
with the arclength definition of the jump mass. Its coefficient
contains the positive normalization of surface area. The estimate
still requires the moving curvature comparison and the turning lemma.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))

open MeasureTheory
open scoped ENNReal
local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_scaled_surface {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ C M N : ℝ, 1 ≤ N ∧ 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < C ∧ 0 < M ∧ ∀ σ : ℝ, 0 < σ →
    ∃ β₀ : E3 × E3 → Cov, ∃ L : ℝ, 0 < L ∧
      ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
      let F' := fun y : E3 => F (c + τ • y)
      let β := β₀ ∘ fluxScalePoint c τ
      ContDiff ℝ ∞ β ∧
      (∀ p ∈ T, β p p.2 = 0 ∧ ‖β p‖ ≤ M ∧ ‖fderiv ℝ β p‖ ≤ L) ∧
      ∀ {S V W K₀ P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T₀ : E3 → ℝ → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary F' S →
      K₀ ⊆ ball (0 : E3) (1 / 4) → 0 < k → 0 < d → d ≤ ρ →
      FluxTurnSelection S V K₀ H d k P A T₀ →
      ∀ {ν : E3 → E3}, (∀ x ∈ S ∩ K, ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
        let Z := fluxContributing S P V d k
        ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
        let s := fluxRadius S P d k
        let Ω := fluxOmega S P d k
        let x := fluxSurfaceTest F' S s f
        let z := fluxSurfaceTurn S ν β s f
        let J₀ := fluxTraceSum Z A T₀ (fun y => f y ^ 2 / s y)
        let W₀ := ∫⁻ y in S, fluxEnergy S f y ∂μ
        let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
        let C₀ := E N * (D₀ * W₀)
        IntegrableOn x Ω μ ∧ IntegrableOn z Ω μ ∧
        FluxWeightedTrace S s f (fun y => f y ^ 2 / s y) J₀ ∧ J₀ < ⊤ ∧
        ∀ u ∈ Ioc (0 : ℝ) (1/4), ∀ δ : ℝ, 0 < δ →
        E (svAreaFactor * ((l - δ) * J₀.toReal) - (∫ y in Ω, x y ∂μ) -
          (∫ y in Ω, z y ∂μ)) ≤
          C₀ + C₀ +
          ((E (4*L+M) + E M * D₀) * W₀ +
          E (|τ| * C) * (∫⁻ y in S, E (f y ^ 2 / s y) ∂μ) +
          E σ * (W₀ ^ (1 / (2 : ℝ)) * (∫⁻ y in S, E ((f y / s y)^2) ∂μ) ^ (1 / (2 : ℝ))) +
          E (2*(π*M)) * W₀) +
          (E ((2*(π*M)) ^ 2 / (4 * δ)) *
              (E (4/(u/4)) * ∫⁻ y in S, fluxStarEnergy S s f u y ∂μ) +
            E ((π*M) * (k/5)) * (D₀ * W₀)) := by
  obtain ⟨ρ,C,M,N,hN,hρ,hρ',hC,hM,h⟩ := flux_scaled_divergence hl hb hh hf hell
  obtain ⟨G,hG,hGauss⟩ := flux_scaled_gauss hl hb hh hf hell
  have hc : ContinuousAt (fun d : ℝ => G * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, G * (2*d)^2 < 1 / 8 := hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η,hη,hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min ρ (η/2),C,M,N,hN,by positivity,(min_le_left _ _).trans hρ',hC,hM,?_⟩
  intro σ hσ
  obtain ⟨B₀,β₀,L,hL,hp'⟩ := h σ hσ
  refine ⟨β₀,L,hL,?_⟩
  intro c τ hτ F' β
  obtain ⟨_,hβ,_,hc',hest⟩ := hp' c τ hτ
  refine ⟨hβ,hc',?_⟩
  intro S V W K₀ P H d k A T₀ hs hp ho hstat hK hk hd hr hsel ν hν Z
  obtain ⟨hr',hd₁⟩ := le_min_iff.mp hr
  have hd₂ := hr'.trans hρ'
  have hsmall' : G * (2*d)^2 < 1 / 8 := by
    apply hsmall
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    linarith only [hη,hd₁]
  have hGauss' := hGauss hτ hs hstat
  obtain ⟨ε,hε,hor,hst⟩ := hest hs hp ho hstat hK hk hd hr' hsel hν
  intro f htest hm s Ω x z J₀ W₀ D₀ C₀
  obtain ⟨hi,hj,hbnd⟩ := hst htest hm
  let a := fun p => k * cappedRadius S d p / 20
  let b := fun p q => fluxRadialA F' S (A p q).1 (A p q).2
  have hw (p : Z) := flux_surface_pull hs hp ho hd hd₂ hk hK hsel p.property hν hG
    hsmall'.le hGauss' htest F' β (hε p) (fun q hq => ⟨(hor p q hq).1,(hor p q hq).2.1⟩)
  have hx (y) (hy : y ∈ S) (hne : x y ≠ 0) : closedBall y (13/4*d) ⊆ V :=
    hm y hy fun he => hne (by simp [x,fluxSurfaceTest,he])
  have hz (y) (hy : y ∈ S) (hne : z y ≠ 0) : closedBall y (13/4*d) ⊆ V :=
    hm y hy fun he => hne (by simp [z,fluxSurfaceTurn,he])
  obtain ⟨hxi,hxe⟩ := flux_signed_change hs hp ho hd hd₂ hk hK hsel hG hsmall'.le hGauss'
    hx (fun p : Z => fluxTestDensity (A p) (b p) f (a p)) (fun p => (hi p).1)
    (fun p => (hw p).mono fun _ h => h.1)
  obtain ⟨hzi,hze⟩ := flux_signed_change hs hp ho hd hd₂ hk hK hsel hG hsmall'.le hGauss'
    hz (fun p : Z => fluxTurningDensity (A p) ν β f (a p) (ε p)) (fun p => (hi p).2)
    (fun p => (hw p).mono fun _ h => h.2)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hsel
  refine ⟨hxi,hzi,(ht htest hm).1.1,hj,?_⟩
  intro u hu δ hδ
  unfold Ω
  rw [hxe,hze,← mul_sub,← mul_sub,ENNReal.ofReal_mul svAreaFactor_pos.le]
  exact hbnd u hu δ hδ

end RemovableSingularityLean.IntrinsicFlux
