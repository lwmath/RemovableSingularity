/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphRegion
public import RemovableSingularityLean.Weights.BandPathPrevious
public import RemovableSingularityLean.Weights.BandPathAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scaled Hölder bound on a graphical disk independent of the sheet count
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

open AffineMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => cappedRadius S (‖x‖ / 100) x

variable {e : E3} {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a₀ : ℝ}

theorem band_graph_modulus (hs : embedded_surface S) (hp : proper_in S P₀)
    (hx : x ∈ S ∩ initialBand M (-(100*i) - 1))
    (hcut : i = 0 ∨ bandCutoff (δ i*M) ≤ relativeCurvatureRadius S x)
    (hball : closedBall x (‖x‖/20) ⊆ P₀)
    {Z : E3 → E3} {γ η H : ℝ} (hH : 0 < H)
    (hb : ∀ y ∈ countDomain S M δ i, relativeCurvatureRadius S y * ‖Z y‖ ≤ B)
    (hm : bandPathModulus S (countDomain S M δ i) Z γ η H) :
    ∃ (e : E3) (j : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) ∧
      tubeWallUnit S x e (s₀/2048) j u ∧ u 0 = 0 ∧
      let g := fun y => x + (s₀/2048) • (j y + u y • e)
      let D := ball (0:Plane) (min 1 (η/2))
      let d := relativeCurvatureRadius S x
      (∀ y ∈ D, g y ∈ countDomain S M δ i ∧ d * ‖Z (g y)‖ ≤ 4*B) ∧
      ∀ p ∈ D, ∀ q ∈ D, d * ‖Z (g p) - Z (g q)‖ ≤ 4*H * dist p q ^ γ := by
  have hx' := hx.2.1
  have hr : 0 < s₀ := cappedRadius_pos hs (by positivity) hx.1
  have hc : s₀ ≤ ‖x‖/100 := cappedRadius_le_cap (by positivity) S x
  obtain ⟨e,j,u,he,hj,h,hu⟩ := tube_ambient_disk hs hp hx.1
    (by positivity : 0 < ‖x‖/100) ((closedBall_subset_closedBall
      (by linarith only [hc,hx'])).trans hball)
  have hg := band_graph_region hs hp hx hcut he h hu
  refine ⟨e,j,u,he,hj,h,hu,?_⟩
  intro g D d
  have hsub : D ⊆ ball (0:Plane) 1 := ball_subset_ball (min_le_left _ _)
  constructor
  · intro y hy
    obtain ⟨hy',_,hd⟩ := hg y (hsub hy)
    exact ⟨hy',(mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb _ hy') (by norm_num))⟩
  intro p hp' q hq
  by_cases heq : p = q
  · subst q
    rw [sub_self,norm_zero,mul_zero]
    positivity
  obtain ⟨X,h₀,h₁,hX,hD,hv⟩ := band_graph_segment he (by positivity) h (min_le_left _ _) hp' hq
  have hmem : MapsTo X I (countDomain S M δ i) := by
    intro t ht
    obtain ⟨z,hz,hz'⟩ := hX ht
    rw [← hz']
    exact (hg z (hsub hz)).1
  have hℓ : dist p q ≤ η := by
    have hu := (mem_ball.mp hp').trans_le (min_le_right _ _)
    have hv := (mem_ball.mp hq).trans_le (min_le_right _ _)
    linarith only [hu,hv,dist_triangle_right p q (0:Plane)]
  obtain ⟨_,hs',hd⟩ := hg p (hsub hp')
  have hv' (t) (ht : t ∈ I) :
      ‖derivWithin X I t‖ ≤ dist p q * cappedRadius S (‖X 0‖/100) (X 0) := by
    rw [h₀,mul_comm (dist p q)]
    exact (hv t ht).trans (mul_le_mul_of_nonneg_right (by linarith only [hr,hs']) dist_nonneg)
  have H' := hm X hmem hD _ (dist_pos.mpr heq) hℓ hv'
  rw [h₀,h₁] at H'
  refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left H' (by norm_num)


end RemovableSingularityLean.Weights
