/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFixedHeight
public import RemovableSingularityLean.OneSidedCurvature.TubeBandFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform comparison and vanishing slope on the band

§6. Fix the chart constants before the
iteration parameters. The large-M threshold works simultaneously
for every qualifying center, side and normal neighbor.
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

theorem tube_band_fixed_height (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    tubeFixedHeight T c e (ρ / 16384) t C K ε := by
  obtain ⟨C,K,hC,hK,h⟩ := tube_fixed_height hN he hs hG hk hsub
  refine ⟨C,K,hC,hK,?_⟩
  intro a b δ hab hδ T Ω hfin hT hp hstat hstable C₀ ε hε
  obtain ⟨η,hη,hheight⟩ := h ε hε
  have hf := tube_band_fixed hN hW he hs hG hk hsub hab hδ hfin hT hp hstat hstable C₀
  filter_upwards [hf (η / 16384) (by positivity)] with M hM
  intro J c hc R hR hlog ρ hσ hball e he' t ht ht' hmem
  obtain ⟨hnear,hpair⟩ := hM c hc hR hlog hσ hball e he' t ht ht' hmem
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  have hcap : ρ ≤ R / 100 := cappedRadius_le_cap (by positivity) T c
  have hone : ρ ≤ 1 := (cappedRadius_le_reciprocal hc _).trans
    (div_le_self zero_le_one (le_add_of_nonneg_right (gapBaseCurvature_nonneg T c)))
  have ha : 0 < ρ / 16384 := by positivity
  refine hheight hT hp hstat hstable ha (by linarith only [hone])
    ((closedBall_subset_closedBall (by linarith only [hcap,hR])).trans hball) ?_ hpair
  apply (div_le_iff₀ ha).mpr
  change t ≤ ρ * (η / 16384) at hnear
  linarith only [hnear]

end RemovableSingularityLean.OneSidedCurvature
