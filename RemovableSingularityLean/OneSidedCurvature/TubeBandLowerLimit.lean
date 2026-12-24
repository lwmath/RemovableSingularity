/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandCurvature
public import RemovableSingularityLean.OneSidedCurvature.TubeBandRadius
public import RemovableSingularityLean.OneSidedCurvature.TubeBandCharge
import RemovableSingularityLean.OneSidedCurvature.TubeBandMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The uniform lower radius comparison on the relaxed band

§6. Combine the reverse path lift with the recentered
curvature estimate at its endpoint. The cap for the second point
is computed at that point. All thresholds precede the choice of
the point and of the normal intersection.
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

theorem tube_band_lower_at_cap (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    ∀ c ∈ T, ∀ {R : ℝ},
    0 < R → -Real.log R ≤ 3 * M / 2 →
    let ρ := cappedRadius T (R / 100) c
    Real.exp (-a * J) / 100 ≤ ρ / R →
    closedBall c ρ ⊆ Ω → (∀ y ∈ B, c + ρ • y ∈ k) →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    c + t • e ∈ T →
    let y := c + t • e
    ∀ H : ℝ, (1 - ε) * ρ ≤ H → (1 - ε) * ρ ≤ cappedRadius T H y := by
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  let ξ := min (1 / 10) (ε / 2)
  have hξ : ξ ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hε),(min_le_left _ _).trans (by norm_num)⟩
  have hξε : 2 * ξ ≤ ε := by
    have hh : ξ ≤ ε / 2 := min_le_right _ _
    linarith only [hh]
  obtain ⟨A,hA,hpaths⟩ := tube_band_paths hN hW he hs hG hk hsub hab hδ hξ
  have hcurv := tube_band_curvature hN hW he hs hG hk hsub hab hδ
    hfin hT hp hstat hstable hξ.1 hA hξ.1
  filter_upwards [hpaths hfin hT hp hstat hstable C₀ ξ ⟨hξ.1,le_rfl⟩,hcurv]
    with M hpath hc'
  intro J c hc R hR hlog ρ hσ hΩ hchart e he' t ht ht' hmem y H hH
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  have hcost := tube_band_charge hpos hξ.1 (R := R) (x := c) le_rfl
    (hpath hR hlog c hc hσ hΩ hchart e he' t ht ht' hmem)
  have hle := mul_le_mul_of_nonneg_right (sub_le_sub_left hξε 1) hpos.le
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ cappedRadius T H y from
    ENNReal.toReal_nonneg),ofReal_cappedRadius]
  refine le_min (ENNReal.ofReal_le_ofReal hH)
    ((ENNReal.ofReal_le_ofReal hle).trans (le_iInf₂ (hcost ?_)))
  intro p hpm hdist q hqm hpair
  obtain ⟨hr,hball,hk'⟩ := tube_band_margin hpos hξ (R := R) le_rfl hΩ hchart hdist
  exact hc' hR hlog hpos hσ p hpm hr hball hk' q hqm hpair

theorem tube_band_lower_limit (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    ∀ c ∈ T, let R := ‖c‖
    0 < R → -Real.log R ≤ 3 * M / 2 →
    let ρ := cappedRadius T (R / 100) c
    Real.exp (-a * J) / 100 ≤ ρ / R →
    closedBall c ρ ⊆ Ω → (∀ y ∈ B, c + ρ • y ∈ k) →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    c + t • e ∈ T →
    let y := c + t • e
    (1 - ε) * ρ ≤ cappedRadius T (‖y‖ / 100) y := by
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  let ξ := min (1 / 10) (ε / 2)
  have hξ : ξ ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hε),(min_le_left _ _).trans (by norm_num)⟩
  have hξε : 2 * ξ ≤ ε := by
    have hh : ξ ≤ ε / 2 := min_le_right _ _
    linarith only [hh]
  obtain ⟨_,_,hradius⟩ := tube_band_radius hN hW he hs hG hk hsub hab hδ
  filter_upwards [tube_band_lower_at_cap hN hW he hs hG hk hsub hab hδ
    hfin hT hp hstat hstable C₀ ε hε,hradius hfin hT hp hstat hstable C₀ ξ hξ.1] with M hM hrad
  intro J c hc R hR hlog ρ hσ hΩ hchart e he' t ht ht' hmem y
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  have hcap : ρ ≤ R / 100 := cappedRadius_le_cap (by positivity) T c
  have hb : (1 - 2 * ξ) * ρ ≤ ‖y‖ / 100 := by
    have H := (hrad c hc hR hlog hσ hΩ hchart e he' t ht ht' hmem).2.1
    have hlow : -(ξ / 100) ≤ ‖y‖ / R - 1 := (abs_le.mp H).1
    have hmul := (le_div_iff₀ hR).mp (show 1 - ξ / 100 ≤ ‖y‖ / R by linarith only [hlow])
    have hn : 0 ≤ 1 - ξ / 100 := by linarith only [hξ.2]
    linarith only [hmul,mul_le_mul_of_nonneg_left hcap hn,mul_pos hξ.1 hpos]
  exact hM c hc hR hlog hσ hΩ hchart e he' t ht ht' hmem _
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left hξε 1) hpos.le).trans hb)

end RemovableSingularityLean.OneSidedCurvature
