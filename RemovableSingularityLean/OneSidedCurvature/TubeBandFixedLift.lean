/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedLift
public import RemovableSingularityLean.OneSidedCurvature.TubeBandFixedHeight
import Mathlib.Tactic.Positivity

/-!
# The projected lift on the band

§6. With the chart constants fixed, choose the
height tolerance so that the projection has differential close to the
identity and its image contains the fixed target disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_band_fixed_lift (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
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
    tubeFixedLift T c e (ρ / 16384) t C K ε := by
  obtain ⟨C,K,hC,hK,h⟩ := tube_band_fixed_height hN hW he hs hG hk hsub
  refine ⟨C,K,hC,hK,?_⟩
  intro a b δ hab hδ T Ω hfin hT hp hstat hstable C₀ ε hε
  let η := min ε (min (1 / 2) ε / (1 + 2 * K))
  have hs' : 0 < 1 + 2 * K := by positivity
  have hη : 0 < η := lt_min hε (div_pos (lt_min (by norm_num) hε) hs')
  have hsmall : (1 + 2 * K) * η ≤ min (1 / 2) ε := by
    rw [mul_comm,← le_div_iff₀ hs']
    exact min_le_right _ _
  filter_upwards [h hab hδ hfin hT hp hstat hstable C₀ η hη] with M hM
  intro J c hc R hR hlog ρ hσ hball e he' t ht ht' hmem
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  exact tube_fixed_lift hT (by positivity : 0 < ρ / 16384) hK hη (min_le_left _ _)
    hsmall (hM c hc hR hlog hσ hball e he' t ht ht' hmem)

end RemovableSingularityLean.OneSidedCurvature
