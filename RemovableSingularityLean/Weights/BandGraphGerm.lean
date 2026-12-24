/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphLanding
public import RemovableSingularityLean.Weights.BandPathComparison
import Mathlib.Tactic.Positivity

/-!
# Identifying the hit and height in a neighborhood of either endpoint
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

theorem band_graph_germ (hs : embedded_surface S) (hb : 0 < b) (he : ‖e‖ = 1)
    (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hu : tubeWallUnit S c e b j u) (hv : tubeWallUnit S c e b j v)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1/32 ∧ ‖fderiv ℝ v z‖ ≤ 1/12)
    (hz : z ∈ D) (hx : c + b • (j z + u z • e) = x)
    {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ}
    (hf : bandPathFrame S M δ i x p n s a) {k : ℝ} (hk : k ∈ s)
    (hy : bandPoint x (n x) (a k x) ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1)
    (hl : ∀ w ∈ D, let g := c + b • (j w + u w • e)
      let N := normalize (e - j (gradient u w))
      0 < H w ∧ (N = gapBaseNormal S g g ∨ N = -gapBaseNormal S g g) ∧
        g + (b * H w) • N ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1) :
    let q := bandGraphCoord j c b ∘ p
    let N := fun w => normalize (e - j (gradient u w))
    let f := bandHit p (n ∘ p) (fun l => a l ∘ p) k
    q x = z ∧ HasFDerivAt q
      (b⁻¹ • j.toContinuousLinearMap.adjoint.comp (svProj (gapBaseNormal S x x))) x ∧
    ∀ᶠ y in 𝓝 x, f y = p y + (b * H (q y)) • N (q y) ∧ |a k (p y)| * ‖p y‖ = b * H (q y) := by
  intro q N f
  obtain ⟨hc,hm,_⟩ := band_path_map hf hk
  obtain ⟨_,⟨_,_,_,_,hsign⟩,_,hpx,hpc,hm',_,hp⟩ := hf
  obtain ⟨hq,hD,hg⟩ := band_graph_foot hb hj hu hz hx hpx hm' hp
  refine ⟨hq,hD,?_⟩
  have ht : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hpc.continuousAt.tendsto,hm'⟩
  have hf' : Tendsto f (𝓝 x) (𝓝[S] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt.tendsto,hm⟩
  have hopen : (fun y => c + b • (j y + v y • e)) '' ball 0 1 ∈ 𝓝[S] (f x) := by
    obtain ⟨w,hw,heq⟩ := hy
    simp only [f,bandHit,Function.comp_apply,hpx,← heq]
    exact (hv.2.2 w hw).2
  filter_upwards [hg,ht.eventually hsign,hm',hf' hopen] with y hg' hsign' hmem hf''
  have hunit := norm_gapBaseNormal hs hmem
  have hn : ‖n (p y)‖ = 1 := by
    rcases hsign'.1 with h|h <;> simpa only [h,norm_neg] using hunit
  have hw : ‖gradient u (q y)‖ ≤ 1 := by
    rw [gradient,(toDual ℝ Plane).symm.norm_map]
    exact (hd (q y) (ball_subset_ball (by norm_num) hg'.1)).1.trans (by norm_num)
  have hl' := hl (q y) hg'.1
  dsimp only at hl'
  rw [← hg'.2] at hl'
  exact band_graph_landing hb he hj hv (fun w h => (hd w h).2) hw
    (mul_pos hb hl'.1) hn hsign'.1 hl'.2.1 hf'' hl'.2.2


end RemovableSingularityLean.Weights
