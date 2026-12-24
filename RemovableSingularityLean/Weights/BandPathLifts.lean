/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphTube
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One stationary lift at the first endpoint for every enlarged label
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_path_lifts (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ C L : ℝ, 1 ≤ C ∧ 0 < L ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x p n s a, bandPathFrame S M δ i x p n s a →
      ∀ y ∈ s, y ≠ 0 → |a y x| ≤ bandIntermediate (δ (i+1)*M) →
      let b := cappedRadius S (‖x‖ / 100) x / 16384
      0 < b ∧ 2*b ≤ 1 ∧ closedBall x (2*b) ⊆ P₀ ∩ k ∧
      ∃ (e : E3) (t : ℝ), x + t • e = bandPoint x (n x) (a y x) ∧
        tubeSheetLift S x e b t C L 2 γ 1 := by
  obtain ⟨C,L,hC,hL,h⟩ := tube_band_regular hN hW (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hk (hsub.trans htarget)
    (by norm_num : (1:ℝ) < 2) hγ
  refine ⟨C,L,hC,hL,?_⟩
  intro δ hd N
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  have hab : (1 / 1000 : ℝ) < 1 / 20 := by norm_num
  filter_upwards [h hab (hd (i+1)) hfin hs hp hstat hstable 1 1 zero_lt_one,
    hball] with M hm hm'
  intro x p n s a hf y hy hy0 ht b
  obtain ⟨hu,hn,hv,hsign,hpos,hsize,hcut,e,he,he',hvec,hmem⟩ :=
    band_path_hit hf hy hy0 ht
  obtain ⟨hx,_,_,hpx,hpc,hm₁,_,hdp⟩ := hf
  have hx' := count_band_subset _ _ hx.1.2
  have hr' : 0 < ‖x‖ := hx.1.2.1
  have hs' := cappedRadius_pos hs (by positivity : 0 < ‖x‖ / 100) hx.1.1
  have hl : -Real.log ‖x‖ ≤ 3 * M / 2 := by
    have H' := hx'.2.2
    rw [add_zero] at H'
    exact H'.le
  have hwall := hm x hx.1.1 hr' hl hcut (hm' x hx') e he' _ hpos hsize hmem
  have hcap := cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x
  have hball' := hm' x hx'
  have hnorm : ‖x‖ < 1 := mem_ball_zero_iff.mp
    (hball' (mem_closedBall_self (by positivity))).1.1
  refine ⟨by unfold b; positivity,?_,?_,e,_,?_,hwall⟩
  · unfold b
    linarith only [hcap,hnorm]
  · exact (closedBall_subset_closedBall (by unfold b; linarith only [hcap,hr'])).trans hball'
  rw [hvec]
  simp only [Function.comp_apply,hpx,bandPoint]


end RemovableSingularityLean.Weights
