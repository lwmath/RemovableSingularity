/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandCenter
import Mathlib.Tactic.Positivity

/-!
# A second physical graph on either normal ray

§6. Use the actual radius capped at R/100. The two
profiles are parametrized at the same physical scale and the lower
profile is tangent at the center. On a smaller disk the vertical graphs
give a positive normal correspondence with vanishing chord distortion.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_band_normal_pair (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∃ ω₀ : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 → Ioi (0:ℝ) → Ioi (0:ℝ),
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {D : ℝ}, 0 < D → ∀ C₀ : ℝ,
    (∀ (z γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)), ∀ᶠ M : ℝ in atTop,
      D * Real.exp (-(b - a) * (δ * M) / 4) ≤ (ω₀ z γ ε).val) ∧
    ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    let τ := D * Real.exp (-(b - a) * J / 4)
    ∀ {R : ℝ}, 0 < R → -Real.log R ≤ 3 * M / 2 →
    ∀ c ∈ T, let ρ := cappedRadius T (R / 100) c
    Real.exp (-a * J) / 100 ≤ ρ / R →
    closedBall c ρ ⊆ Ω → (∀ y ∈ B, c + ρ • y ∈ k) →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    c + t • e ∈ T →
    t ≤ ρ * τ ∧ τ ≤ 1 ∧
    ∃ (i : Plane →ₗᵢ[ℝ] E3) (v v₀ : Plane → ℝ),
      let g := fun y => c + (ρ * d) • (i y + v y • e)
      ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
      tubeWallUnit T c e (ρ * d) i v ∧ tubeWallUnit T c e (ρ * d) i v₀ ∧
      v₀ 0 = 0 ∧ fderiv ℝ v₀ 0 = 0 ∧ g 0 = c + t • e ∧
      (∀ y ∈ ball 0 1, d * (v y - v₀ y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
      (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature T (g y) ≤ C / ρ) ∧
      (∀ (z γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
        τ ≤ (ω₀ z γ ε).val → tubeWallSmall (v - v₀) z.val γ.val ε.val) ∧
      ∀ ε : Ioi (0:ℝ), ε.val ≤ 1 / 4 →
        τ ≤ (ω₀ ⟨3 / 4,by constructor <;> norm_num⟩ ⟨1 / 2,by constructor <;> norm_num⟩ ε).val →
        tubeNormalPatch T c e (ρ * d) i v₀ v ε.val := by
  obtain ⟨d,hd,C,hC,ω₀,hcenter⟩ := tube_band_center_pair hN hW he hs hG hk hsub hab hδ
  refine ⟨d,hd,C,hC,ω₀,?_⟩
  intro T Ω hfin hT hp hstat hstable D hD C₀
  obtain ⟨hlim,hstep⟩ := hcenter hfin hT hp hstat hstable zero_lt_one hD C₀
  refine ⟨hlim,?_⟩
  filter_upwards [hstep] with M hM
  intro J τ R hR hlog c hc ρ hσ hΩ hchart e he' t ht ht' hmem
  have hρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  exact hM hR hlog hσ c hc hρ (one_mul ρ).le le_rfl hΩ hchart e he' t ht (Or.inr ht') hmem

end RemovableSingularityLean.OneSidedCurvature
