/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandNormal
public import RemovableSingularityLean.OneSidedCurvature.TubeFoot
import Mathlib.Tactic.Positivity

/-!
# A reverse normal pair with small intrinsic travel

§6. The single threshold for the heights is chosen after
the upper graph radius has been fixed. The resulting foot lies on
the selected sheet and the return step is no longer than the
initial separation.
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

theorem tube_band_foot (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    ‖e‖ = 1 ∧ t ≤ ρ * ε ∧ ∃ p ∈ T, tubeNormalStep T t p c ∧
      intrinsicEDist T y p ≤ ENNReal.ofReal (3 * t) := by
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  obtain ⟨d,hd,_,_,_,hpair⟩ := tube_band_normal_pair hN hW he hs hG hk hsub hab hδ
  obtain ⟨_,hstep⟩ := hpair hfin hT hp hstat hstable zero_lt_one C₀
  have hP := lt_add_one (4 * (3 / δ + 2 * a) / (b - a))
  have htol := lt_min hε (div_pos hd.1 (by norm_num : (0:ℝ) < 4))
  filter_upwards [hstep,tube_band_area hab hδ hP hfin zero_lt_one zero_lt_one htol 0]
    with M hM hsmall
  intro J c hc R hR hlog ρ hσ hΩ hchart e he' t ht ht' hmem y
  obtain ⟨htτ,_,i,v,_,hn,hi,hv,_,_,_,h0,_⟩ := hM hR hlog c hc hσ hΩ hchart e he' t ht ht' hmem
  have hρ : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsmall.1.2
  refine ⟨hn,htτ.trans (mul_le_mul_of_nonneg_left h₁ hρ.le),
    tube_foot hT (mul_pos hρ hd.1) hn hi hv ht ?_ h0⟩
  rw [mul_div_assoc]
  exact htτ.trans (mul_le_mul_of_nonneg_left h₂ hρ.le)

end RemovableSingularityLean.OneSidedCurvature
