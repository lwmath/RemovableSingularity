/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphChanges
public import RemovableSingularityLean.Weights.BandGraphDist
public import RemovableSingularityLean.Weights.BandGraphGeometry
public import RemovableSingularityLean.Weights.BandPathInside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both geometric errors on the actual pair of sheets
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

theorem band_graph_tube (hs : embedded_surface S) {γ C L B ℓ t : ℝ} {y : E3}
    (hb : 0 < b) (hcap : cappedRadius S (‖x‖ / 100) x = 16384 * b)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) (h₁ : ℓ ≤ 1) (hxy : ‖x - y‖ ≤ ℓ * (16384*b))
    {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p q n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ}
    (hf : bandPathFrame S M δ i x p n s a) (hg : bandPathFrame S M δ i y q n s a)
    {k : ℝ} (hk : k ∈ s)
    (hx : x + t • e = bandPoint x (n x) (a k x))
    (hr : intrinsicEDist S x y < ENNReal.ofReal (b / 2))
    (ht : intrinsicEDist S (bandPoint x (n x) (a k x)) (bandPoint y (n y) (a k y)) <
      ENNReal.ofReal (b / 8))
    (hC : 1 ≤ C) (hL : 0 < L) (hB : 0 < B) (h : tubeSheetLift S x e b t C L 2 γ 1)
    (hgeo : ∀ {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}, ‖e‖ = 1 →
      (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) → tubeWallUnit S x e b j u → u 0 = 0 →
      (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1/32) →
      ∀ {H : Plane → ℝ}, (∀ z ∈ D, DifferentiableAt ℝ H z) →
      nhBound D γ (L*H 0) H → nhBound D γ (L*H 0) (fderiv ℝ H) →
      let F := fun z => H z • normalize (e - j (gradient u z))
      (∀ z ∈ D, DifferentiableAt ℝ F z) ∧ nhBound D γ (B*(L*H 0)) (fderiv ℝ F)) :
    let P := svProj (gapBaseNormal S x x)
    let Q := svProj (gapBaseNormal S y y)
    let f := fun t => bandHit t (n ∘ t) (fun l => a l ∘ t) k
    ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 → ‖P-Q‖ ≤ 4*ℓ →
    ‖fderiv ℝ (f p) x - fderiv ℝ (f q) y‖ ≤ (4+B*L*(16384^γ+4))*ℓ^γ ∧
    relativeCurvatureRadius S x * ‖bandPatchY p a x k - bandPatchY q a y k‖ ≤
      16384*(2*(2+4*(C*L))*(C*L))*(16384^γ+5)*ℓ^γ := by
  intro P Q f hp hq hdiff
  obtain ⟨j,u,v,H,he,hj,hu,hv,hu₀,_,_,hd,_,hH,hDH,hx₀,_,hY₀,hcov,_,_,_,_,_,hcov',hl⟩ := h
  have z : (0:Plane) ∈ D := mem_ball_self (by norm_num)
  obtain ⟨w,hw,hy⟩ := hcov y hr
  have hzw := band_graph_dist hb hj hy hxy
  have hc (z) (hz : z ∈ D) := (hl z hz).2.2.2.2.2.1.differentiableAt one_ne_zero
  have hr' : 0 < ‖x‖ := hf.1.1.2.1
  have hd' : ‖x-y‖ ≤ ℓ * ‖x‖ := by
    refine hxy.trans (mul_le_mul_of_nonneg_left ?_ hℓ.le)
    rw [← hcap]
    exact (cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans (by linarith only [hr'])
  have ht' (r) (hr : r ∈ D) := (hl r hr).2.2.2.2.2.2
  have hlog := band_graph_log hC (ht' _ z).1 (fun r hr => (ht' r hr).2.2.2.2.1) hH hDH
  obtain ⟨hF,hFD⟩ := hgeo he hj hu hu₀ (fun r hr => (hd r hr).1) hc hH hDH
  have hFD' := nh_mono hFD (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hL.le (ht' _ z).2.1) hB.le)
  have hmem (r) (h : r ∈ D) := Set.mem_image_of_mem
    (fun z => x + b • (j z + v z • e)) (hl r h).1
  rw [← hx] at ht
  obtain ⟨r,hrr,heq⟩ := hcov' _ ht
  refine band_graph_changes hs hb hcap hγ hℓ h₁ hd' hzw he hj hu hv
    (fun r h => ⟨(hd r h).1,(hd r h).2.1⟩) z hw hx₀ hy hf hg hk ?_ ?_ hc ?_
    hlog hF hFD' hp hq hdiff
  · rw [← hx,← hY₀,(hl 0 z).2.2.2.2.1]
    exact hmem _ z
  · rw [← heq,(hl r hrr).2.2.2.2.1]
    exact hmem _ hrr
  intro r hr
  refine ⟨(ht' _ hr).1,(ht' _ hr).2.2.2.2.2.2.1,?_⟩
  exact ⟨_,(hl r hr).1,(hl r hr).2.2.2.2.1.symm⟩


end RemovableSingularityLean.Weights
