/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnAngular
import RemovableSingularityLean.IntrinsicFlux.FluxScaledGauss
import RemovableSingularityLean.OneSidedCurvature.MassPatch
import RemovableSingularityLean.IntrinsicFlux.FluxScaleGapBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Angular control for arbitrary interface tolerance

§5. Fix the gap margin at one
eighth and use the enlarged chart of radius three quarters.
The Gauss ceiling and the gap parameters are independent of
the translation and dilation.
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

theorem flux_angular_tolerance {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y : E3, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ ∀ u ∈ Ioc (0:ℝ) (1/4), ∀ ε : ℝ, 0 < ε → ∀ H d k M L : ℝ,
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
        IntegrableOn (fluxSurfaceTurn S ν β s f) Ω μ ∧
        E |∫ y in Ω, fluxSurfaceTurn S ν β s f y ∂μ| ≤
          N * (W₀ + W₁) + E ε * J₀ := by
  obtain ⟨l',hl',hl₁,hgap⟩ := flux_scale_gap_bounds hl hb hf hell
  obtain ⟨G,hG,hGauss⟩ := flux_scaled_gauss hl hb (fun y _ => hh y) hf hell
  have hc : ContinuousAt (fun d : ℝ => G * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, G * (2*d)^2 < 1 / 8 := hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η,hη,hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min (1/8) (η/2),by positivity,min_le_left _ _,?_⟩
  intro u hu ε hε H d k M L
  obtain ⟨N,hN,hbound⟩ := flux_turn_angular (ρ := 1/8) (by norm_num) hl' hl₁ hu hε H d k M L
  refine ⟨N,hN,?_⟩
  intro c τ hτ F' β hM hL hβ hval S V W K₀ P A T₀ hs hp ho hstat hK hk hd hρ hsel
    ν hν f htest hm s Ω J₀ W₀ W₁
  obtain ⟨hd',hdη⟩ := le_min_iff.mp hρ
  have hsm : G * (2*d)^2 < 1 / 8 := by
    apply hsmall
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    linarith only [hη,hdη]
  have hg := hGauss hτ hs (massStationary.of_open ho hp.1 hstat)
  obtain ⟨hreg,hder⟩ := hgap hτ
  have hmar : ∀ p ∈ S ∩ K, W ∈ 𝓝 p ∧ ball p (2*(1/8)) ⊆ ball (0:E3) (3/4) := by
    intro p h
    refine ⟨ho.mem_nhds (hp.1 h.1),fun z hz => mem_ball.mpr ?_⟩
    exact (dist_triangle z p 0).trans_lt
      (by linarith only [mem_closedBall.mp h.2,mem_ball.mp hz])
  exact (hbound (Function.uncurry F') _ isOpen_ball (fun y => hh (c + τ • y))
    hreg hder hstat hmar hs hp ho hd hd' hk hK hsel hν hG hsm.le hg htest hm
    hL hβ (fun p h => (hval p h).2) hM (fun p h => (hval p h).1))

end RemovableSingularityLean.IntrinsicFlux
