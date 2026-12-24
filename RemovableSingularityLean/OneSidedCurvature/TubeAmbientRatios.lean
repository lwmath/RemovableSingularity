/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAmbientLower
import RemovableSingularityLean.OneSidedCurvature.TubeFootCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform ratio limits at arbitrary ambient neighbors

§6. Compare in both directions at the common cap using the
relaxed cutoff. At the end vary the cap at the neighbor itself.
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

theorem tube_ambient_ratios (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    Real.exp (-a * J) / 40 ≤ ρ / R →
    closedBall c (R / 20) ⊆ Ω ∩ k →
    ∀ y ∈ T, ‖y - c‖ ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    |‖y‖ / R - 1| ≤ ε ∧ |cappedRadius T (‖y‖ / 100) y / ρ - 1| ≤ ε := by
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  let η := min (1 / 4) (ε / 8)
  have hη : 0 < η := by unfold η; positivity
  have hs₁ : η ≤ 1 / 4 := min_le_left _ _
  have hs₂ : η ≤ ε / 8 := min_le_right _ _
  filter_upwards [tube_ambient_separation hab hδ C₀ hη,
    tube_ambient_lower hN hW he hs hG hk hsub hab hδ hfin hT hp hstat hstable C₀ η hη]
    with M hsep hl
  intro J c hc R hR hlog ρ hcut hball y hy hyc
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  have hcap : ρ ≤ R / 100 := cappedRadius_le_cap (by positivity) T c
  have hcut₀ : Real.exp (-a * J) / 80 ≤ ρ / R :=
    le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num)) hcut
  have hd := hyc.trans (hsep hR hcut₀)
  have hnear : ‖y - c‖ ≤ R / 200 := by
    linarith only [hd,hcap,hR,mul_le_mul_of_nonneg_right hs₁ hpos.le]
  let q := cappedRadius T (R / 100) y
  have hlo : (1 - η) * ρ ≤ q :=
    hl hR hlog hball c hc (by rw [sub_self,norm_zero]; positivity) hcut₀ y hy hyc
  have hq : 0 < q := cappedRadius_pos hT (by positivity : 0 < R / 100) hy
  have hcut' : Real.exp (-a * J) / 80 ≤ q / R := by
    rw [le_div_iff₀ hR] at hcut ⊢
    linarith only [hcut,hlo,hpos,mul_le_mul_of_nonneg_right hs₁ hpos.le]
  have hback : (1 - η) * q ≤ ρ :=
    hl hR hlog hball y hy hnear hcut' c hc (by rwa [norm_sub_rev])
  have hq₂ : q ≤ 2 * ρ := by
    linarith only [hback,hq,mul_le_mul_of_nonneg_right hs₁ hq.le]
  have htravel : intrinsicEDist T y y ≤ ENNReal.ofReal ‖y - c‖ := by
    rw [intrinsicEDist_self hy]
    exact bot_le
  have hdiff : |‖y‖ - R| ≤ ‖y - c‖ := abs_norm_sub_norm_le y c
  have hup : cappedRadius T (‖y‖ / 100) y ≤ q + ‖y - c‖ :=
    tube_foot_cap (by positivity) (norm_nonneg _) htravel
      (by linarith only [(abs_le.mp hdiff).2,norm_nonneg (y - c)])
  have hdown : q ≤ cappedRadius T (‖y‖ / 100) y + ‖y - c‖ :=
    tube_foot_cap (by positivity) (norm_nonneg _) htravel
      (by linarith only [(abs_le.mp hdiff).1,norm_nonneg (y - c)])
  have ht := hd.trans (mul_le_mul_of_nonneg_right hs₂ hpos.le)
  constructor
  · rw [div_sub_one hR.ne',abs_div,abs_of_pos hR,div_le_iff₀ hR]
    exact hdiff.trans (by linarith only [ht,mul_le_mul_of_nonneg_left hcap hε.le,mul_pos hε hR])
  rw [div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos,abs_le]
  constructor
  · linarith only [hlo,hdown,ht,mul_le_mul_of_nonneg_right hs₂ hpos.le,mul_pos hε hpos]
  · linarith only [hback,hup,ht,mul_le_mul_of_nonneg_right hs₂ hq.le,
      mul_le_mul_of_nonneg_left hq₂ hε.le,mul_pos hε hpos]

end RemovableSingularityLean.OneSidedCurvature
