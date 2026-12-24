/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandLifts
public import RemovableSingularityLean.OneSidedCurvature.TubeBandNormal
public import RemovableSingularityLean.OneSidedCurvature.TubeBandIterate
import RemovableSingularityLean.OneSidedCurvature.TubeBandMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifts over the two full time intervals of the band argument

§6. Use scale ξσ at every center, with σ the initial
capped radius. All step thresholds hold simultaneously for a
finite number of multipliers fixed before choosing the surface.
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

theorem tube_band_paths (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {ξ : ℝ} (hξ : ξ ∈ Ioc (0:ℝ) 1) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ C₀ : ℝ, ∀ η ∈ Ioc (0:ℝ) ξ, ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    let τ := Real.exp (-(b - a) * J / 4)
    ∀ {R : ℝ}, 0 < R → -Real.log R ≤ 3 * M / 2 →
    ∀ x ∈ T, let σ := cappedRadius T (R / 100) x
    Real.exp (-a * J) / 100 ≤ σ / R →
    closedBall x σ ⊆ Ω → (∀ z ∈ B, x + σ • z ∈ k) →
    ∀ e : E3, e = gapBaseNormal T x x ∨ e = -gapBaseNormal T x x →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    x + t • e ∈ T →
    tubeBandPaths T x (x + t • e) σ ξ (1 + η).toNNReal
      (tubeNormalStep T (ξ * σ * (A * τ))) := by
  obtain ⟨d,hd,C,hC,hlocal⟩ := tube_band_lifts hN hW he hs hG hk hsub hab hδ
  obtain ⟨m,hm⟩ := exists_nat_gt (16 / (ξ * d))
  let D := fun n : ℕ => (1 + 6 * C) ^ n
  have hD (n) : 0 < D n := by unfold D; positivity
  refine ⟨D m,hD m,?_⟩
  intro T Ω hfin hT hp hstat hstable C₀ η hη
  let ε := η / 1572
  have hε : ε ∈ Ioc (0:ℝ) (1 / 1572) := by
    exact ⟨div_pos hη.1 (by norm_num),div_le_div_of_nonneg_right
      (hη.2.trans hξ.2) (by norm_num)⟩
  have heq : 1 + 1572 * ε = 1 + η := by unfold ε; ring
  have hsteps := (eventually_all_finite (finite_Iio m)).mpr fun n _ =>
    hlocal hfin hT hp hstat hstable hξ.1 (hD n) C₀ ε hε
  obtain ⟨_,_,_,_,_,hpair⟩ := tube_band_normal_pair hN hW he hs hG hk hsub hab hδ
  obtain ⟨_,hfirst⟩ := hpair hfin hT hp hstat hstable hξ.1 C₀
  filter_upwards [hsteps,hfirst] with M hM hM'
  intro J τ R hR hlog x hx σ hσ hΩ hchart e he' t ht ht' hy
  have hpos : 0 < σ := cappedRadius_pos hT (by positivity : 0 < R / 100) hx
  have hnear : t ≤ ξ * σ * τ := by
    rw [mul_comm ξ σ,mul_assoc]
    exact (hM' hR hlog x hx hσ hΩ hchart e he' t ht ht' hy).1
  have hL : ((1 + η).toNNReal : ℝ) ≤ 1 + ξ := by
    rw [Real.coe_toNNReal _ (add_nonneg zero_le_one hη.1.le)]
    exact add_le_add_right hη.2 _
  refine tube_band_iterate hpos hξ.1 hd.1 hC (show 0 < τ from Real.exp_pos _) hL hx hy hm.le
    ⟨e,he',t,⟨ht,hnear⟩,rfl⟩ ?_
  intro n hn p hpm q hqm hdist hstep
  obtain ⟨hrad,hΩ',hchart'⟩ := tube_band_margin hpos hξ (R := R) le_rfl hΩ hchart hdist
  obtain ⟨v,hv,s,hs',rfl⟩ := hstep
  have H := hM n hn hR hlog hσ p hpm (mul_pos hξ.1 hpos) le_rfl hrad hΩ' hchart'
    v hv s hs'.1 (Or.inl hs'.2) hqm
  dsimp only at H
  rw [heq] at H
  exact H

end RemovableSingularityLean.OneSidedCurvature
