/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandLowerLimit
import RemovableSingularityLean.OneSidedCurvature.TubeBandFoot
import RemovableSingularityLean.OneSidedCurvature.TubeFootMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Both uniform ratio limits on the band

§6. Project the first point onto the second
sheet and apply the relaxed comparison back to the first point.
Use the same reference R for both comparisons and return to the
actual cap of the second point in the final bound.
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

theorem tube_band_ratios (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    Real.exp (-a * J) / 20 ≤ ρ / R →
    closedBall c (R / 20) ⊆ Ω ∩ k →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    c + t • e ∈ T →
    let y := c + t • e
    |‖y‖ / R - 1| ≤ ε ∧ |cappedRadius T (‖y‖ / 100) y / ρ - 1| ≤ ε := by
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  let δ₀ := min (1 / 12) (ε / 8)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hsmall : δ₀ ≤ 1 / 12 := min_le_left _ _
  have hsmall' : δ₀ ≤ ε / 8 := min_le_right _ _
  have hl := tube_band_lower_limit hN hW he hs hG hk hsub hab hδ hfin hT hp hstat hstable C₀
  have hr := tube_band_lower_at_cap hN hW he hs hG hk hsub hab hδ hfin hT hp hstat hstable C₀
  have hf := tube_band_foot hN hW he hs hG hk hsub hab hδ hfin hT hp hstat hstable C₀
  filter_upwards [hl (1 / 2) (by norm_num),hl ε hε,hr δ₀ hδ₀,hf δ₀ hδ₀]
    with M hhalf hlower hback hfoot
  intro J c hc R hR hlog ρ hσ hball e he' t ht ht' hmem y
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  have hcap : ρ ≤ R / 100 := cappedRadius_le_cap (by positivity) T c
  obtain ⟨hΩ,hk'⟩ := tube_foot_margin hR hpos hcap
    (p := c) (by rw [sub_self,norm_zero]; positivity) hball
  have hcut : Real.exp (-a * J) / 100 ≤ ρ / R :=
    le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num)) hσ
  obtain ⟨hn,hnear,p,hpT,hstep,hd⟩ := hfoot c hc hR hlog hcut hΩ hk' e he' t ht ht' hmem
  have hy : ‖y - c‖ = t := by
    unfold y
    rw [add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_of_nonneg ht.le]
  have ht₁ : t ≤ ρ / 12 := by
    rw [← mul_one_div]
    exact hnear.trans (mul_le_mul_of_nonneg_left hsmall hpos.le)
  have ht₂ : t ≤ ρ * (ε / 8) := hnear.trans (mul_le_mul_of_nonneg_left hsmall' hpos.le)
  have hb := hhalf c hc hR hlog hcut hΩ hk' e he' t ht ht' hmem
  obtain ⟨hpc,hcut',hu⟩ := tube_foot_bounds hR hcap hσ ht ht₁ hy.le hb hd
  let σ := cappedRadius T (R / 100) p
  have hσp : 0 < σ := cappedRadius_pos hT (by positivity : 0 < R / 100) hpT
  have hσc : σ ≤ R / 100 := cappedRadius_le_cap (by positivity) T p
  obtain ⟨hΩ',hk''⟩ := tube_foot_margin hR hσp hσc hpc hball
  obtain ⟨n,hn',s,hs',hreturn⟩ := hstep
  have hcm : p + s • n ∈ T := hreturn ▸ hc
  have hrv : (1 - δ₀) * σ ≤ ρ := by
    have H := hback p hpT hR hlog hcut' hΩ' hk'' n hn' s hs'.1
      (hs'.2.trans ht') hcm (R / 100)
      ((mul_le_of_le_one_left hσp.le (sub_le_self _ hδ₀.le)).trans hσc)
    rw [← hreturn] at H
    exact H
  have hup : cappedRadius T (‖y‖ / 100) y ≤ (1 + ε) * ρ := by
    have H : σ ≤ 2 * ρ := by
      linarith only [hrv,mul_le_mul_of_nonneg_right hsmall hσp.le,hσp]
    refine hu.trans ?_
    linarith only [hrv,ht₂,mul_le_mul_of_nonneg_right hsmall' hσp.le,
      mul_le_mul_of_nonneg_left H hε.le,mul_pos hε hpos]
  constructor
  · rw [div_sub_one hR.ne',abs_div,abs_of_pos hR,div_le_iff₀ hR]
    refine (abs_norm_sub_norm_le y c).trans (hy.le.trans ?_)
    linarith only [ht₂,mul_le_mul_of_nonneg_left hcap hε.le,mul_pos hε hR]
  · have hlo := hlower c hc hR hlog hcut hΩ hk' e he' t ht ht' hmem
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hpos,div_le_iff₀ hpos]
    exact ⟨by rw [add_comm,← sub_eq_add_neg]; exact hlo,by rwa [add_comm ε 1]⟩

end RemovableSingularityLean.OneSidedCurvature
