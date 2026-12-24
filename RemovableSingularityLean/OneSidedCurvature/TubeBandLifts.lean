/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandCenter
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalLifts
import Mathlib.Tactic.Linarith

/-!
# A uniform short lift at any admissible center of the band

§6. The input separation can be the original one
or a fixed multiple of the smaller chart scale times the band
exponential. This allows another lift from the resulting pair.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_band_lifts (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {ξ D : ℝ}, 0 < ξ → 0 < D → ∀ C₀ : ℝ,
    ∀ ε : ℝ, ε ∈ Ioc (0:ℝ) (1 / 1572) →
    ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    let τ := D * Real.exp (-(b - a) * J / 4)
    ∀ {R : ℝ}, 0 < R → -Real.log R ≤ 3 * M / 2 →
    ∀ {σ : ℝ}, Real.exp (-a * J) / 100 ≤ σ / R →
    ∀ c ∈ T, ∀ {ρ : ℝ}, 0 < ρ → ξ * σ ≤ ρ → ρ ≤ cappedRadius T (R / 100) c →
    closedBall c ρ ⊆ Ω → (∀ y ∈ B, c + ρ • y ∈ k) →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t →
    (t ≤ ρ * τ ∨ t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R) →
    c + t • e ∈ T →
    let y := c + t • e
    let L := (1 + 1572 * ε).toNNReal
    let K := 6 * (ρ * (C * τ))
    tubePathLift T c y (ρ * d / 8) L (tubeNormalStep T K) ∧
    tubePathLift T y c (ρ * d / 8) L (fun z p => tubeNormalStep T K p z) := by
  obtain ⟨d,hd,C,hC,ω₀,hcenter⟩ := tube_band_center_pair hN hW he hs hG hk hsub hab hδ
  refine ⟨d,hd,C,hC,?_⟩
  intro T Ω hfin hT hp hstat hstable ξ D hξ hD C₀ ε hε
  obtain ⟨hlim,hstep⟩ := hcenter hfin hT hp hstat hstable hξ hD C₀
  let z : Ioo (0:ℝ) 1 := ⟨3 / 4,by constructor <;> norm_num⟩
  let γ : Ioo (0:ℝ) 1 := ⟨1 / 2,by constructor <;> norm_num⟩
  let tol : Ioi (0:ℝ) := ⟨ε,hε.1⟩
  filter_upwards [hstep,hlim z γ tol] with M hM hsmall
  intro J τ R hR hlog σ hσ c hc ρ hpos hξσ hrad hΩ hchart e he' t ht ht' hmem y L K
  obtain ⟨_,_,i,v,u,hn,hi,hv,hu,hu0,hdu,h0,hgap,_,_,hp'⟩ :=
    hM hR hlog hσ c hc hpos hξσ hrad hΩ hchart e he' t ht ht' hmem
  have H := tube_normal_lifts (K := ρ * (C * τ)) hT (mul_pos hpos hd.1) hn hi hu hv hu0 hdu hε
    (fun x hx => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgap x hx).2 hpos.le)
    (hp' tol (hε.2.trans (by norm_num)) hsmall)
  change c + (ρ * d) • (i 0 + v 0 • e) = c + t • e at h0
  dsimp only at H
  rw [h0] at H
  exact H

end RemovableSingularityLean.OneSidedCurvature
