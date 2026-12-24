/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphSegment
public import RemovableSingularityLean.Weights.BandInitialSlope
public import RemovableSingularityLean.Weights.BandPathComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The fixed margin in the band and the scale of the graphical patch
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

theorem band_graph_region (hs : embedded_surface S) (hp : proper_in S P₀)
    (hx : x ∈ S ∩ initialBand M (-(100*i) - 1))
    (hcut : i = 0 ∨ bandCutoff (δ i*M) ≤ relativeCurvatureRadius S x)
    (he : ‖e‖ = 1) (h : tubeWallUnit S x e (s₀/2048) j u) (hu : u 0 = 0) :
    let g := fun y => x + (s₀/2048) • (j y + u y • e)
    ∀ y ∈ ball (0:Plane) 1, g y ∈ countDomain S M δ i ∧
      s₀ ≤ 2 * cappedRadius S (‖g y‖/100) (g y) ∧
      relativeCurvatureRadius S x ≤ 4 * relativeCurvatureRadius S (g y) := by
  intro g y hy
  have hx' := hx.2.1
  have hr : 0 < s₀ := cappedRadius_pos hs (by positivity) hx.1
  have hc : s₀ ≤ ‖x‖ := (cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans
    (by linarith only [hx'])
  obtain ⟨X,h₀,h₁,hX,hD,hv⟩ := band_graph_segment he (by positivity) h le_rfl
    (mem_ball_self (by norm_num)) hy
  have hz : X 0 = x := by simpa [hu] using h₀
  have hS : MapsTo X I S := by
    intro t ht
    obtain ⟨z,hz',hz''⟩ := hX ht
    rw [← hz'']
    exact (h.2.2 z hz').1
  have hl (t) (ht : t ∈ I) :
      ‖derivWithin X I t‖ ≤ (1/2) * cappedRadius S (‖X 0‖/100) (X 0) := by
    rw [hz]
    refine (hv t ht).trans ?_
    have hdist : dist (0:Plane) y ≤ 1 := by rw [dist_comm]; exact (mem_ball.mp hy).le
    exact (mul_le_of_le_one_right (by positivity) hdist).trans (by linarith only [hr])
  have H := band_path_radii hp hS hD (by norm_num : (0:ℝ) ≤ 1/2) le_rfl hl
    (right_mem_Icc.mpr zero_le_one)
  change X 1 = g y at h₁
  rw [hz,h₁] at H
  have hyS : g y ∈ S := (h.2.2 y hy).1
  have hy' : 0 < ‖g y‖ := norm_pos_iff.mpr (hp.1 hyS).2
  have hd := H.1.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hd' := band_path_comparison hx' hy' hd H.2.1
  refine ⟨⟨⟨hyS,hy',?_⟩,?_⟩,H.2.1,hd'⟩
  · have hb := abs_le.mp (band_initial_log (M := M) hx' hy' (by norm_num) le_rfl hd)
    exact ⟨by linarith only [hb.2,hx.2.2.1],by linarith only [hb.1,hx.2.2.2]⟩
  rcases hcut with h₀|h₀
  · exact Or.inl h₀
  exact Or.inr (by linarith only [h₀,hd',show 0 < bandCutoff (δ i*M) from exp_pos _])


end RemovableSingularityLean.Weights
