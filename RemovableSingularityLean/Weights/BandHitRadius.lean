/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFrame
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing relative curvature radii across an entire count

§6. A factor of two suffices to move
the induction bound to a center from any of its hits.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace
local notation "Form" => E3 →L[ℝ] ℝ

open NormedSpace
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : E3 → ℝ}

theorem band_hit_radius (hs : embedded_surface S) (h : bandNeighbors S)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a → ∀ y ∈ s,
        relativeCurvatureRadius S x ≤ 2 * relativeCurvatureRadius S (bandHit p n a y x) := by
  obtain ⟨_,_,_,_,hcomp⟩ := h
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  filter_upwards [hcomp _ (hd (i+1)) 1 (1/4) (by norm_num),band_length_small (hd (i+1))]
    with M hm hT
  intro x hx p n s a hf y hy
  obtain ⟨hpx,_,_,_,_,_,hsign,_,ha,heq,_,hc,_⟩ := hf
  let z := bandHit p n a y x
  have hz : z ∈ countDomain S M δ i := (hc y hy).2.2.2
  have hu : ‖n x‖ = 1 := by
    have hn := hsign.self_of_nhds
    rw [hpx] at hn
    have hu' := norm_gapBaseNormal hs hx.1.1
    rcases hn with h'|h' <;> simpa only [h',norm_neg] using hu'
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hr' : 0 < ‖z‖ := hz.1.2.1
  have hcut := hx.2.resolve_left (by omega)
  have hc' : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
  obtain ⟨hratio,hsratio⟩ := (hm x ⟨hx.1.1,count_band_subset _ _ hx.1.2⟩).1
    (by linarith only [hcut,hc']) z hz.1.1 (by
      dsimp only [z,bandHit]
      rw [hpx,heq y hy,band_point_dist hu,one_mul]
      exact mul_le_mul_of_nonneg_right (((ha y).mp hy).1.trans hT.2) hr.le)
  have hs' := cappedRadius_pos hs (by positivity : 0 < ‖x‖ / 100) hx.1.1
  have h₁ : ‖z‖ ≤ 5/4 * ‖x‖ :=
    (div_le_iff₀ hr).mp (by linarith only [(abs_le.mp hratio).2])
  have h₂ : 3/4 * cappedRadius S (‖x‖ / 100) x ≤ cappedRadius S (‖z‖ / 100) z :=
    (le_div_iff₀ hs').mp (by linarith only [(abs_le.mp hsratio).1])
  change relativeCurvatureRadius S x ≤ 2 * relativeCurvatureRadius S z
  rw [relativeCurvatureRadius,relativeCurvatureRadius,← mul_div_assoc,div_le_div_iff₀ hr hr']
  linarith only [mul_le_mul_of_nonneg_left h₁ hs'.le,mul_le_mul_of_nonneg_right h₂ hr.le,
    mul_pos hs' hr]

end RemovableSingularityLean.Weights
