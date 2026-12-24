/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandLifts
import RemovableSingularityLean.OneSidedCurvature.TubeNormalCurvature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Curvature comparison at every admissible endpoint

§6. Recenter at the base endpoint and take
the scale ξσ. The pair is on the central normal. The error in the
normalized Hessian can be chosen after fixing the chart radius d,
independently of the endpoints and of the path.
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

theorem tube_band_curvature (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {ξ A η : ℝ}, 0 < ξ → 0 < A → 0 < η →
    ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    let τ := Real.exp (-(b - a) * J / 4)
    ∀ {R : ℝ}, 0 < R → -Real.log R ≤ 3 * M / 2 →
    ∀ {σ : ℝ}, 0 < σ → Real.exp (-a * J) / 100 ≤ σ / R →
    let ρ := ξ * σ
    ∀ p ∈ T, ρ ≤ cappedRadius T (R / 100) p →
    closedBall p ρ ⊆ Ω → (∀ z ∈ B, p + ρ • z ∈ k) →
    ∀ q ∈ T, tubeNormalStep T (ρ * (A * τ)) p q →
      gapBaseCurvature T q ≤ gapBaseCurvature T p + η / σ := by
  obtain ⟨d,hd,C,hC,ω₀,hcenter⟩ := tube_band_center_pair hN hW he hs hG hk hsub hab hδ
  intro T Ω hfin hT hp hstat hstable ξ A η hξ hA hη
  obtain ⟨hlim,hstep⟩ := hcenter hfin hT hp hstat hstable hξ hA 0
  let r : Ioo (0:ℝ) 1 := ⟨1 / 2,by constructor <;> norm_num⟩
  let ε : Ioi (0:ℝ) := ⟨η * ξ * d / 2,half_pos (mul_pos (mul_pos hη hξ) hd.1)⟩
  filter_upwards [hstep,hlim r r ε] with M hM hsmall
  intro J τ R hR hlog σ hpos hσ ρ p hpm hrad hΩ hchart q hqm hpair
  obtain ⟨e,he',t,ht,rfl⟩ := hpair
  have hρ := mul_pos hξ hpos
  obtain ⟨_,_,i,v,u,hn,hi,hv,hu,hu0,hdu,h0,_,_,hconv,_⟩ :=
    hM hR hlog hσ p hpm hρ le_rfl hrad hΩ hchart e he' t ht.1 (Or.inl ht.2) hqm
  have H := tube_normal_curvature hT (mul_pos hρ hd.1) hn hi hu hv hu0 hdu
    ε.property (hconv r r ε hsmall)
  have heq : 2 * (ε.val / (ξ * σ * d)) = η / σ := by
    have := hd.1
    change 2 * (η * ξ * d / 2 / (ξ * σ * d)) = η / σ
    field_simp
  change p + (ξ * σ * d) • (i 0 + v 0 • e) = p + t • e at h0
  rw [h0,heq] at H
  exact H

end RemovableSingularityLean.OneSidedCurvature
