/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellIntegral
public import RemovableSingularityLean.Weights.BandMomentTerminal
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import Mathlib.Tactic.Linarith

/-!
# The jump bound from the actual weak equation

§7. The radius cap precedes the choice of cells and tests.
The only finiteness input is for the same jump integral as in the trace estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius


local notation "μ" => surfaceMeasure E3
local notation "U" => ball (0:E3) 1

theorem band_moment_cell_flux {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (c : E3) (σ : ℝ), ‖c‖ + |σ|/2 ≤ 1/2 →
    let F' := fun x => F (c + σ • x)
    ∀ {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
      {ν : E3 → E3}, embedded_surface S → proper_in S W → IsOpen W →
    stationary (N := E3) F' S W → d ∈ Ioc (0:ℝ) r₀ → 0 < k → K ⊆ ball (0:E3) (1/4) →
    FluxTurnSelection S V K H d k P A T →
    ContinuousOn ν S → (∀ x ∈ S, euclideanUnitNormal S x (ν x)) → (∀ x ∈ S, 0 < ‖x‖) →
    ∀ {D : Set E3} {f : E3 → ℝ} {Y : E3 → E3} {b : E3 → ℝ},
    D ⊆ S → MeasurableSet D → (∀ x ∈ D, D ∈ 𝓝[S] x) →
    ContinuousOn (fun x => svAreaFactor • Y x) D →
    LocallyLipschitzOn S f → (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
    (∀ x ∈ S, x ∉ D → f =ᶠ[𝓝[S] x] fun _ => 0) →
    (∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let u := fun x => ψ x * b x
      let v := fun x => ⟪Y x,gapBaseGradient S ψ x⟫
      IntegrableOn u D μ ∧ IntegrableOn v D μ ∧ (∫ x in D, u x ∂μ) = (∫ x in D, v x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ S x) →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → ∀ η t : ℝ,
    let Z := fluxContributing S P V d k
    let ψ := bandPsi φ η t
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F' S P d k
    let z := fun x => ψ (r x) / ψ (s x) - 1
    let g := fun x => f x^2 * (1 + z x)
    let Y₁ := fun x => svAreaFactor • Y x
    let J := fluxTraceSum Z A T (fun x => f x^2 * ‖Y₁ x‖ * bandMomentJump F' S P d k ψ x)
    IntegrableOn (bandMomentDefect S Y b g) S μ → J < ⊤ →
      |∫ x in S, bandMomentDefect S Y b g x ∂μ| ≤ J.toReal := by
  obtain ⟨r₀,G,hr₀,hG,ht⟩ := band_moment_terminal hl hb hh hF hell
  refine ⟨r₀,hr₀,?_⟩
  intro c σ hscale F' S W V K P H d k A T ν hs hp ho hstat hd hk hK hsel hc hunit hpos
    D f Y b hD hm hrel hy hf hbuf hz hw φ hφ η t Z ψ s r z g Y₁ J hi hJ
  obtain ⟨hd',hsmall,hGauss,ε,hε,hor,hbound⟩ :=
    ht c σ hscale hs hp ho hstat hd hk hK hsel hc hunit
  obtain ⟨_,hh',hF',hell'⟩ := flux_scale_inputs hb hh hF hell hscale
  have hν (x) (hx : x ∈ S) : ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y) :=
    ⟨hc x hx,(eventually_mem_nhdsWithin).mono hunit⟩
  have hY := band_moment_terminal_continuous hrel hf.continuousOn hy hz
  have he := band_moment_cell_integral hl hh' hF' hell' hs hp ho hd.1 hk hsel hd' hK hG
    hsmall hGauss hD hm hf hbuf hz hw hφ η t hν hpos hY ε hε hor hi
  rw [he,abs_neg]
  exact (ENNReal.ofReal_le_iff_le_toReal hJ.ne).mp
    (hbound hf hbuf hrel hy hz hφ η t).2

end RemovableSingularityLean.Weights
