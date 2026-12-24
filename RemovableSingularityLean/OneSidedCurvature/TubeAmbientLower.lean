/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAmbientFoot
public import RemovableSingularityLean.OneSidedCurvature.TubeAmbientSeparation
public import RemovableSingularityLean.OneSidedCurvature.TubeBandLowerLimit
import RemovableSingularityLean.OneSidedCurvature.TubeFootMargin
import RemovableSingularityLean.OneSidedCurvature.TubeFootCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One-way comparison at a common cap

§6. The starting point can move slightly off the center.
Use intrinsic travel to its neighbor's foot, then the normal estimate
at the foot with cutoff λ/100. Zero normal distance needs no estimate.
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

theorem tube_ambient_lower (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    ∀ {R : ℝ}, 0 < R → -Real.log R ≤ 3 * M / 2 →
    ∀ {c : E3}, closedBall c (R / 20) ⊆ Ω ∩ k →
    ∀ x ∈ T, ‖x - c‖ ≤ R / 200 →
    let σ := cappedRadius T (R / 100) x
    Real.exp (-a * J) / 80 ≤ σ / R →
    ∀ y ∈ T, ‖y - x‖ ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    (1 - ε) * σ ≤ cappedRadius T (R / 100) y := by
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  let η := min (1 / 20480) (ε / 16)
  have hη : 0 < η := by unfold η; positivity
  have hs₁ : η ≤ 1 / 20480 := min_le_left _ _
  have hs₂ : η ≤ ε / 16 := min_le_right _ _
  filter_upwards [tube_ambient_separation hab hδ C₀ hη,
    tube_band_lower_at_cap hN hW he hs hG hk hsub hab hδ hfin hT hp hstat hstable C₀ η hη]
    with M hsep hl
  intro J R hR hlog c hball x hx hxc σ hcut y hy hyx
  have hr : 0 < R / 100 := by positivity
  have hpos : 0 < σ := cappedRadius_pos hT hr hx
  have hcap : σ ≤ R / 100 := cappedRadius_le_cap hr.le T x
  have hd := hyx.trans (hsep hR hcut)
  have hd' : ‖y - x‖ ≤ σ / 20480 := by
    linarith only [hd,mul_le_mul_of_nonneg_right hs₁ hpos.le]
  have hΩ := (tube_foot_margin hR hpos hcap
    (show ‖x - c‖ ≤ R / 100 by linarith only [hxc,hR]) hball).1
  obtain ⟨p,hpT,hpy,hpx,htravel,hnormal⟩ := tube_ambient_foot hT hp hx hr hΩ hd'
  let q := cappedRadius T (R / 100) p
  have hq : 0 < q := cappedRadius_pos hT hr hpT
  have hqcap : q ≤ R / 100 := cappedRadius_le_cap hr.le T p
  have hclose : σ ≤ q + 6 * ‖y - x‖ :=
    tube_foot_cap hr.le (by positivity) htravel (le_add_of_nonneg_right (by positivity))
  have hpc : ‖p - c‖ ≤ R / 100 :=
    (norm_sub_le_norm_sub_add_norm_sub p x c).trans (by linarith only [hpx,hxc,hd',hcap,hR])
  have hcut' : Real.exp (-a * J) / 100 ≤ q / R := by
    rw [le_div_iff₀ hR] at hcut ⊢
    linarith only [hcut,hclose,hd',hpos]
  obtain ⟨hΩ',hk'⟩ := tube_foot_margin hR hq hqcap hpc hball
  have hle : (1 - η) * q ≤ q := mul_le_of_le_one_left hq.le (sub_le_self _ hη.le)
  have hm : (1 - η) * q ≤ cappedRadius T (R / 100) y := by
    rcases hnormal with rfl | ⟨n,hn,t,ht,hreturn⟩
    · exact hle
    have hmem : p + t • n ∈ T := hreturn ▸ hy
    rw [hreturn]
    exact hl p hpT hR hlog hcut' hΩ' hk' n hn t ht.1 (ht.2.trans (hpy.trans hyx))
      hmem (R / 100) (hle.trans hqcap)
  refine le_trans ?_ hm
  have hlow := mul_le_mul_of_nonneg_left (show σ - 6 * ‖y - x‖ ≤ q by linarith only [hclose])
    (show 0 ≤ 1 - η by linarith only [hs₁])
  linarith only [hlow,mul_nonneg hη.le (norm_nonneg (y - x)),hd,
    mul_le_mul_of_nonneg_right hs₂ hpos.le,mul_pos hε hpos]

end RemovableSingularityLean.OneSidedCurvature
