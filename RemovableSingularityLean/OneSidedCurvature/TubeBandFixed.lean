/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFrameDisk
public import RemovableSingularityLean.OneSidedCurvature.TubeBandLowerLimit
import RemovableSingularityLean.OneSidedCurvature.TubeFrameTilt
import RemovableSingularityLean.OneSidedCurvature.TubeFootMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform intrinsic disk for a normal neighbor on the band

§6. Use the small graph only at the centers
to control tilt. The lower radius comparison permits taking fresh
tangent disks at both points with radius independent of the wall
constants. In units of the original capped radius the resulting
base disk contains the intrinsic ball of radius 1/32768.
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

theorem tube_band_fixed (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    t ≤ ρ * ε ∧ tubeFixedDisk T c e (ρ / 16384) t := by
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  obtain ⟨d,hd,_,_,_,hpair⟩ := tube_band_normal_pair hN hW he hs hG hk hsub hab hδ
  obtain ⟨hscale,hstep⟩ := hpair hfin hT hp hstat hstable zero_lt_one C₀
  let z : Ioo (0:ℝ) 1 := ⟨1 / 2,by constructor <;> norm_num⟩
  let η : Ioi (0:ℝ) := ⟨1 / 64,by norm_num⟩
  have hP := lt_add_one (4 * (3 / δ + 2 * a) / (b - a))
  have htol := lt_min hε (by norm_num : (0:ℝ) < 1 / 262144)
  have hl := tube_band_lower_at_cap hN hW he hs hG hk hsub hab hδ hfin hT hp hstat hstable C₀
  filter_upwards [hstep,hscale z z η,tube_band_area hab hδ hP hfin zero_lt_one zero_lt_one htol 0,
    hl (1 / 2) (by norm_num)] with M hM hsmall hsize hlower
  intro J c hc R hR hlog ρ hσ hball e he' t ht ht' hmem
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  have hcap : ρ ≤ R / 100 := cappedRadius_le_cap (by positivity) T c
  obtain ⟨hΩ,hk'⟩ := tube_foot_margin hR hpos hcap
    (p := c) (by rw [sub_self,norm_zero]; positivity) hball
  have hcut : Real.exp (-a * J) / 100 ≤ ρ / R :=
    le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num)) hσ
  obtain ⟨htτ,_,i,v,u,hn,hi,hv,hu,_,hd0,h0,_,_,hs',_⟩ :=
    hM hR hlog c hc hcut hΩ hk' e he' t ht ht' hmem
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsize.1.2
  have hnear : t ≤ ρ * (1 / 262144) := htτ.trans (mul_le_mul_of_nonneg_left h₂ hpos.le)
  refine ⟨htτ.trans (mul_le_mul_of_nonneg_left h₁ hpos.le),?_⟩
  obtain ⟨m,hm,htilt⟩ := tube_frame_tilt hT (mul_pos hpos hd.1) hn hi hu hv hd0
    (hs' z z η hsmall)
  change c + (ρ * d) • (i 0 + v 0 • e) = c + t • e at h0
  rw [h0] at hm
  have h₃ : ρ / 2 ≤ ρ := half_le_self hpos.le
  have hρ : ρ / 2 ∈ Ioc (0:ℝ) 1 :=
    ⟨half_pos hpos,h₃.trans ((cappedRadius_le_reciprocal hc _).trans
      (div_le_self zero_le_one (le_add_of_nonneg_right (gapBaseCurvature_nonneg T c))))⟩
  have hr : ρ / 2 ≤ cappedRadius T (R / 100) (c + t • e) := by
    rw [show ρ / 2 = (1 - 1 / 2) * ρ by ring]
    exact hlower c hc hR hlog hcut hΩ hk' e he' t ht ht' hmem (R / 100)
      (by linarith only [hcap,hpos])
  have hy : ‖c + t • e - c‖ ≤ R / 100 := by
    rw [add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_of_nonneg ht.le]
    linarith only [hnear,hcap,hpos]
  have hΩ' := (tube_foot_margin hR hρ.1 (h₃.trans hcap) hy hball).1
  rw [show ρ / 16384 = ρ / 2 * (1 / 8192) by ring]
  exact tube_frame_disk hT hp hc hmem (by positivity : 0 < R / 100) hρ h₃ hr
    ((closedBall_subset_closedBall h₃).trans hΩ) hΩ' he' hm htilt ht (by linarith only [hnear])

end RemovableSingularityLean.OneSidedCurvature
