/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellFlux
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The cell estimate with the divergence and the physical fields

§7. The weak right hand side is the negative of the
divergence. The cutoff and its squared weight enter the same error
identity on the entire annulus.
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

private theorem band_moment_cell_factor {S : Set E3} {χ W : E3 → ℝ}
    (hW : ∀ x ∈ S, χ x ≠ 0 → 0 < W x)
    {ψ : ℝ → ℝ} (hψ : ∀ t, 0 < ψ t) (s r : E3 → ℝ) :
    let f := fun x => χ x * √(W x * ψ (s x))
    let g := fun x => χ x^2 * W x * ψ (r x)
    let g' := fun x => f x^2 * (1 + (ψ (r x) / ψ (s x) - 1))
    ∀ x ∈ S, g =ᶠ[𝓝[S] x] g' := by
  intro f g g' x _
  filter_upwards [self_mem_nhdsWithin] with y hy
  by_cases hn : χ y = 0
  · simp [g,g',f,hn]
  have h := hψ (s y)
  dsimp only [g,g',f]
  rw [mul_pow,sq_sqrt (mul_pos (hW _ hy hn) h).le,← add_sub_assoc,add_sub_cancel_left]
  field_simp

theorem band_moment_cell_fields {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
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
    S ∩ V ⊆ K →
    ∀ {D : Set E3} {χ W₀ : E3 → ℝ} {Y : E3 → E3} {D₀ A₀ q u r₁ : E3 → ℝ},
    D ⊆ S → MeasurableSet D → (∀ x ∈ D, D ∈ 𝓝[S] x) →
    LocallyLipschitzOn S χ → LocallyLipschitzOn S W₀ → (∀ x ∈ S, χ x ≠ 0 → 0 < W₀ x) →
    let Y₀ := fun x => fluxIntrinsicTensor F' S x (Y x)
    let Y₁ := fun x => svAreaFactor • Y₀ x
    ContinuousOn Y₁ D →
    (∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let u := fun x => ψ x * (-D₀ x)
      let v := fun x => ⟪Y₀ x,gapBaseGradient S ψ x⟫
      IntegrableOn u D μ ∧ IntegrableOn v D μ ∧ (∫ x in D, u x ∂μ) = (∫ x in D, v x ∂μ) ∧
        ∀ᵐ x ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ S x) →
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → ∀ η t θ : ℝ,
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F' S P d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t
    let ρ := fun x => ψ (r x) / ψ (s x)
    let T' := fun x => joP F' (x,gapBaseNormal S x x)
    let G := gapBaseGradient S (fun y => log (r y))
    let Z := fun x => ‖x‖⁻¹ • bandZ S W₀ θ x
    let f := fun x => χ x * √(W₀ x * ψ (s x))
    let H' := fun x => (2*√(W₀ x * ψ (s x))) • gapBaseGradient S χ x +
      (θ*f x) • (‖x‖⁻¹ • bandR S x)
    let U₁ := fun x => ρ x*(f x^2*A₀ x + f x^2*(q x+u x+r₁ x))
    let W₁ := fun x => ρ x*(f x^2*T' x (Y x) (Z x - b (r x) • G x) +
      f x*T' x (Y x) (H' x))
    let J := fluxTraceSum (fluxContributing S P V d k) A T
      (fun x => f x^2 * ‖Y₁ x‖ * bandMomentJump F' S P d k ψ x)
    LocallyLipschitzOn S f → (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
    (∀ x ∈ S, x ∉ D → f =ᶠ[𝓝[S] x] fun _ => 0) →
    (∀ᵐ x ∂(μ).restrict S, f x ≠ 0 → DifferentiableWithinAt ℝ (fun y => log (r y)) S x) →
    (∀ᵐ x ∂(μ).restrict S, f x ≠ 0 → -D₀ x = A₀ x + q x + u x + r₁ x) →
    IntegrableOn U₁ S μ → IntegrableOn W₁ S μ → J < ⊤ →
      (∫ x in S, U₁ x ∂μ) ≤ (∫ x in S, W₁ x ∂μ) + J.toReal := by
  obtain ⟨r₀,hr₀,hflux⟩ := band_moment_cell_flux hl hb hh hF hell
  refine ⟨r₀,hr₀,?_⟩
  intro c σ hscale F' S W V K P H d k A T ν hs hp ho hstat hd hk hK hsel hc hunit hpos hSV
    D χ W₀ Y D₀ A₀ q u r₁ hD hm hrel hχ hw hW Y₀ Y₁ hy hweak φ hφ η t θ s r ψ b ρ T'
    G Z f H' U₁ W₁ J hf hbuf hz hr hdiv hi hj hJ
  let g := fun x => f x^2 * (1 + (ψ (r x) / ψ (s x) - 1))
  have hψ (w : ℝ) : 0 < ψ w := exp_pos _
  obtain ⟨_,hh',hF',_⟩ := flux_scale_inputs hb hh hF hell hscale
  have hreg (x) (hx : x ∈ S) (hx' : f x ≠ 0) :
      ContDiffAt ℝ 3 (Function.uncurry F') (x,gapBaseNormal S x x) ∧
        ∀ z (a : ℝ), F' x (a • z) = |a| * F' x z := by
    have hu : x ∈ U := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) (hK (hSV
      ⟨hx,hbuf x hx hx' (mem_closedBall_self (mul_nonneg (by norm_num) hd.1.le))⟩))
    exact ⟨hF' _ hu _ (norm_ne_zero_iff.mp (by rw [norm_gapBaseNormal hs hx]; norm_num)),hh' _ hu⟩
  have he := band_moment_cell_identity (P := P) (F := F') hs hpos hφ η t θ d k hχ hw hW Y
    D₀ A₀ q u r₁ hreg hr hdiv
  have heq : (fun x => U₁ x - W₁ x) =ᵐ[(μ).restrict S]
      bandMomentDefect S Y₀ (fun x => -D₀ x) g := by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),he] with x hx h
    have h' := band_moment_cell_factor hW hψ s r x hx
    exact (congrArg₂ (· - ·) h.1 h.2).trans
      (band_moment_defect_germ hx h' Y₀ (fun x => -D₀ x))
  have hi' : IntegrableOn (bandMomentDefect S Y₀ (fun x => -D₀ x) g) S μ :=
    (hi.sub hj).congr_fun_ae heq
  have h := hflux c σ hscale hs hp ho hstat hd hk hK hsel hc hunit hpos hD hm hrel
    (Y := Y₀) (b := fun x => -D₀ x) hy hf hbuf hz hweak hφ η t hi' hJ
  have he' := (le_abs_self _).trans h
  rw [← integral_congr_ae heq,integral_sub hi hj] at he'
  linarith only [he']

end RemovableSingularityLean.Weights
