/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSheetLog
public import RemovableSingularityLean.Weights.BandPathHit
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform logarithmic height gradient on the enlarged list

§6. This includes labels outside the current cutoff.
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

theorem band_path_sheet (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : K ⊆ φ.target)
    {S k : Set E3} (hk : IsCompact k) (hsub : k ⊆ K) (hfin : μ (S ∩ k) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x,
      ∀ p n s a, bandPathFrame S M δ i x p n s a → ∀ y ∈ s,
        y ≠ 0 → |a y x| ≤ bandIntermediate (δ (i+1)*M) →
        relativeCurvatureRadius S x * ‖bandPatchY p a x y‖ ≤ C := by
  obtain ⟨_,L,_,hL,h⟩ := tube_band_regular hN hW (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hk (hsub.trans htarget)
    (by norm_num : (1:ℝ) < 2) (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
  refine ⟨16384 * L,by positivity,?_⟩
  intro δ hd N
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  have hab : (1 / 1000 : ℝ) < 1 / 20 := by norm_num
  filter_upwards [h hab (hd (i+1)) hfin hs hp hstat hstable 1 1 zero_lt_one,
    hball] with M hm hm'
  intro x p n s a hf y hy hy0 ht
  obtain ⟨hu,hn,hv,hsign,hpos,hsize,hcut,e,he,he',hvec,hmem⟩ :=
    band_path_hit hf hy hy0 ht
  obtain ⟨hx,_,_,hpx,hpc,hm₁,_,hdp⟩ := hf
  have hr : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  have hx' := count_band_subset _ _ hx.1.2
  have hr' : 0 < ‖x‖ := hx.1.2.1
  have hs' := cappedRadius_pos hs (by positivity : 0 < ‖x‖ / 100) hx.1.1
  have hl : -Real.log ‖x‖ ≤ 3 * M / 2 := by
    have H' := hx'.2.2
    rw [add_zero] at H'
    exact H'.le
  have hwall := hm x hx.1.1 hr' hl hcut (hm' x hx') e he' _ hpos hsize hmem
  have hpd : ‖fderiv ℝ p x‖ ≤ 1 := by
    rw [hdp.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact tube_proj_le (norm_gapBaseNormal hs hx.1.1) v
  exact band_sheet_log (a := fun j => a j ∘ p) (y := y) hpc hn hr hu.continuousAt hv hs hm₁
    hsign hpx hpd (by positivity) he hvec rfl hL hwall


end RemovableSingularityLean.Weights
