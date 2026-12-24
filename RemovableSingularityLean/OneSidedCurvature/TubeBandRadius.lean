/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandNormal
import RemovableSingularityLean.OneSidedCurvature.TubeBandLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radial convergence and a preliminary lower bound for the intrinsic radius

§6. Take the cap from each point separately. The error
in the ambient radius is uniform on the relaxed band. The lower bound
for the second intrinsic radius may still depend on the band parameters.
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

theorem tube_band_radius (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧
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
    t ≤ ρ * ε ∧ |‖y‖ / R - 1| ≤ ε / 100 ∧
      ρ * κ ≤ cappedRadius T (‖y‖ / 100) y := by
  obtain ⟨d,hd,C,hC,ω₀,hpair⟩ := tube_band_normal_pair hN hW he hs hG hk hsub hab hδ
  refine ⟨min (d / 2) (1 / (1 + C)),lt_min (half_pos hd.1) (by positivity),?_⟩
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  obtain ⟨_,hstep⟩ := hpair hfin hT hp hstat hstable zero_lt_one C₀
  have hP := lt_add_one (4 * (3 / δ + 2 * a) / (b - a))
  filter_upwards [hstep,tube_band_area hab hδ hP hfin zero_lt_one zero_lt_one hε 0]
    with M hM hsmall
  intro J c hc R hR hlog ρ hσ hΩ hchart e he' t ht ht' hmem y
  obtain ⟨htτ,hτ,i,v,v₀,hn,hi,hv,_,_,_,hcenter,_,hcurv,_⟩ :=
    hM hR hlog c hc hσ hΩ hchart e he' t ht ht' hmem
  have hρ : ρ ∈ Ioc (0 : ℝ) 1 :=
    ⟨cappedRadius_pos hT (by positivity : 0 < R / 100) hc,
      (cappedRadius_le_reciprocal hc _).trans
        (div_le_self zero_le_one (le_add_of_nonneg_right (gapBaseCurvature_nonneg T c)))⟩
  have hcap : ρ ≤ R / 100 := cappedRadius_le_cap (by positivity) T c
  have hdist : ‖y - c‖ = t := by
    unfold y
    rw [add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_of_nonneg ht.le]
  have hnear : ‖y - c‖ ≤ ρ := by
    rw [hdist]
    exact htτ.trans (mul_le_of_le_one_right hρ.1.le hτ)
  have htε := htτ.trans (mul_le_mul_of_nonneg_left hsmall.1.2 hρ.1.le)
  refine ⟨htε,?_,tube_band_lower hρ hd hC hcap hnear hn hi hv hcenter hcurv⟩
  have hnorm : |‖y‖ - R| ≤ t := (abs_norm_sub_norm_le y c).trans hdist.le
  rw [div_sub_one hR.ne',abs_div,abs_of_pos hR,div_le_iff₀ hR]
  exact hnorm.trans (htε.trans ((mul_le_mul_of_nonneg_right hcap hε.le).trans (by
    linarith only)))

end RemovableSingularityLean.OneSidedCurvature
