/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSheetRegular
public import RemovableSingularityLean.OneSidedCurvature.TubeBandFixedLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear first derivative bounds on the band

§2 and §6. On the fixed disk the same lift
has C¹,γ control linear in the central height. The second order
Sobolev estimate here is for the vertical gap only.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open NormedSpace Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

@[expose] def tubeSheetLift (T : Set E3) (c e : E3) (a t C L p γ ε : ℝ) : Prop :=
  ∃ (i : Plane →ₗᵢ[ℝ] E3) (u v H : Plane → ℝ),
    let N := fun x => e - i (gradient u x)
    let s := fun x => H x / ‖N x‖
    let P := fun x => x - s x • gradient u x
    let g := fun x => c + a • (i x + u x • e)
    let f := fun x => c + a • (i x + v x • e)
    let Y := fun x => g x + (a * H x) • normalize (N x)
    ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
    tubeWallUnit T c e a i u ∧ tubeWallUnit T c e a i v ∧
    u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧ v 0 = t / a ∧
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) ∧
    dtNormBound (v - u) (1 / 2) p γ (L * H 0) ∧
    nhBound D γ (L * H 0) H ∧ nhBound D γ (L * H 0) (fderiv ℝ H) ∧
    g 0 = c ∧ H 0 = t / a ∧ Y 0 = c + t • e ∧
    (∀ p : E3, intrinsicEDist T c p < ENNReal.ofReal (a / 2) → ∃ z ∈ D, g z = p) ∧
    P 0 = 0 ∧ InjOn P D ∧ ball 0 (1 / 8) ⊆ P '' D ∧
    InjOn Y D ∧ f '' ball 0 (1 / 8) ⊆ Y '' D ∧
    (∀ p : E3, intrinsicEDist T (c + t • e) p < ENNReal.ofReal (a / 8) → p ∈ Y '' D) ∧
    ∀ x ∈ D, P x ∈ ball 0 1 ∧ ContDiffAt ℝ 1 P x ∧
      ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ Plane‖ ≤ ε ∧
      v (P x) = u x + s x ∧ Y x = f (P x) ∧ ContDiffAt ℝ 1 H x ∧ 0 < H x ∧
      H x ≤ ε ∧ ‖fderiv ℝ H x‖ ≤ ε ∧
      H x ≤ C * H 0 ∧ H 0 ≤ C * H x ∧
      H x ∈ Icc ((v x - u x) / 2) (6 * (v x - u x)) ∧
      (normalize (N x) = gapBaseNormal T (g x) (g x) ∨ normalize (N x) = -gapBaseNormal T (g x) (g x)) ∧
      Y x ∈ T

theorem tube_band_regular (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {p γ : ℝ} (hp : 1 < p) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ C L : ℝ, 1 ≤ C ∧ 0 < L ∧
    ∀ {a b δ : ℝ}, a < b → 0 < δ →
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    ∀ c ∈ T, let R := ‖c‖
    0 < R → -Real.log R ≤ 3 * M / 2 →
    let ρ := cappedRadius T (R / 100) c
    Real.exp (-a * J) / 20 ≤ ρ / R →
    closedBall c (R / 20) ⊆ Ω ∩ k →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    c + t • e ∈ T →
    tubeSheetLift T c e (ρ / 16384) t C L p γ ε := by
  obtain ⟨L,b₀,hL,hb₀,hreg⟩ := tube_sheet_regular he hs hG hk hsub hp hγ
  obtain ⟨C,K,hC,_,h⟩ := tube_band_fixed_lift hN hW he hs hG hk hsub
  refine ⟨C,L,hC,hL,?_⟩
  intro a b δ hab hδ T Ω hfin hT hpr hstat hstable C₀ ε hε
  let η := min ε b₀
  have hη : 0 < η := lt_min hε hb₀
  have hle : η ≤ ε := min_le_left _ _
  filter_upwards [h hab hδ hfin hT hpr hstat hstable C₀ η hη] with M hM
  intro J c hc R hR hlog ρ hσ hball e he' t ht ht' hmem
  obtain ⟨i,u,v,H,hn,hi,hu,hv,hu0,hd0,hv0,hgap,_,_,hg,hH0,hy,hcore,h0,hinj,
    hcov,hY,hcover,hcore',hall⟩ := hM c hc hR hlog hσ hball e he' t ht ht' hmem
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  have hcap : ρ ≤ R / 100 := cappedRadius_le_cap (by positivity) T c
  have hone : ρ ≤ 1 := (cappedRadius_le_reciprocal hc _).trans
    (div_le_self zero_le_one (le_add_of_nonneg_right (gapBaseCurvature_nonneg T c)))
  have ha : 0 < ρ / 16384 := by positivity
  have heq : H 0 = v 0 := hH0.trans hv0.symm
  have hvb : v 0 ≤ b₀ := by
    rw [← heq]
    obtain ⟨_,_,_,_,_,_,_,hh,_⟩ := hall 0 (mem_ball_self (by norm_num))
    exact hh.trans (min_le_right _ _)
  obtain ⟨hgap',hreg₀,hreg₁⟩ := hreg hT hpr hstat hstable ha (by linarith only [hone])
    ((closedBall_subset_closedBall (by linarith only [hcap,hR])).trans hball)
    hn hi hu hv hu0 hvb hgap hd0 H heq (fun z hz =>
      ⟨(hall z hz).1,(hall z hz).2.2.2.1⟩)
  refine ⟨i,u,v,H,hn,hi,hu,hv,hu0,hd0,hv0,hgap,hgap',hreg₀,hreg₁,hg,hH0,hy,hcore,h0,hinj,
    hcov,hY,hcover,hcore',?_⟩
  intro x hx
  obtain ⟨hm,hc',hd,hv',hy',hh,hp',h₁,h₂,hrest⟩ := hall x hx
  exact ⟨hm,hc',hd.trans hle,hv',hy',hh,hp',h₁.trans hle,h₂.trans hle,hrest⟩

end RemovableSingularityLean.OneSidedCurvature
