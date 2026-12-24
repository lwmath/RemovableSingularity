/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Returning to the preceding band

§6. Each step removes a strip of logarithmic width
100 at each end. The radius ratios put every counted point back
in the preceding band. The cutoff comparison leaves a factor of two
above the preceding normalized region.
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

@[expose] noncomputable def countBand (M : ℝ) (i : ℕ) : Set E3 :=
  initialBand M (-(100 * i))

theorem count_band_subset (M : ℝ) (i : ℕ) : countBand M i ⊆ initialBand M 0 := by
  rintro x ⟨hn,hl,hr⟩
  exact ⟨hn,by linarith only [hl,Nat.cast_nonneg (α := ℝ) i],
    by linarith only [hr,Nat.cast_nonneg (α := ℝ) i]⟩

theorem count_band_return {M : ℝ} {i : ℕ} {x y : E3} (hx : x ∈ countBand M (i+1))
    (hr : |‖y‖ / ‖x‖ - 1| ≤ 1 / 4) :
    y ∈ countBand M i := by
  obtain ⟨hn,hl,hu⟩ := hx
  obtain ⟨hl',hu'⟩ := abs_le.mp hr
  have hp : 0 < ‖y‖ / ‖x‖ := by linarith only [hl']
  have hy : 0 < ‖y‖ := by simpa only [zero_mul] using (lt_div_iff₀ hn).mp hp
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  have hc : (‖y‖ / ‖x‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [hl']
  rw [Real.log_inv,Real.log_div hy.ne' hn.ne'] at h₂
  rw [Real.log_div hy.ne' hn.ne'] at h₁
  unfold logRadius at hl hu
  rw [Nat.cast_succ] at hl hu
  refine ⟨hy,?_,?_⟩ <;> unfold logRadius
  · linarith only [hl,h₁,hu']
  · linarith only [hu,h₂,hc]

theorem count_band_radius {S : Set E3} {x y : E3} {L : ℝ}
    (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hcut : bandCutoff L / 10 < relativeCurvatureRadius S x)
    (hr : |‖y‖ / ‖x‖ - 1| ≤ 1 / 4)
    (hs : |cappedRadius S (‖y‖ / 100) y / cappedRadius S (‖x‖ / 100) x - 1| ≤ 1 / 4) :
    bandCutoff L / 20 < relativeCurvatureRadius S y := by
  have hposL : 0 < bandCutoff L := Real.exp_pos _
  rw [relativeCurvatureRadius,lt_div_iff₀ hx] at hcut
  have hpos : 0 < cappedRadius S (‖x‖ / 100) x := (by positivity : 0 < bandCutoff L / 10 * ‖x‖).trans hcut
  have hs' : 3/4 * cappedRadius S (‖x‖ / 100) x ≤ cappedRadius S (‖y‖ / 100) y :=
    (le_div_iff₀ hpos).mp (by linarith only [(abs_le.mp hs).1])
  have hr' : ‖y‖ ≤ 5/4 * ‖x‖ :=
    (div_le_iff₀ hx).mp (by linarith only [(abs_le.mp hr).2])
  rw [relativeCurvatureRadius,lt_div_iff₀ hy]
  linarith only [hcut,hs',mul_pos hposL hx,mul_le_mul_of_nonneg_left hr' hposL.le]

end RemovableSingularityLean.Weights
