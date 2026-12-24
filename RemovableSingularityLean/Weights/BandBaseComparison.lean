/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDiskSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing the actual base weights in the counting disks

§6 for the first step. The explicit base profile gives a
comparison independent of the scale, the center and the smoothing.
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


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

theorem band_base_comparison {S : Set E3} {α ε M : ℝ} (hp : proper_in S P₀)
    (ha : α ∈ Icc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1)
    (hm : 0 < initialMass S α ε M) {y z : E3} (hy : y ∈ S) (hz : z ∈ S)
    (hd : intrinsicEDist S y z < E (cappedRadius S (‖y‖ / 100) y / 16384)) :
    initialWeight S α ε M y ≤ exp 3 * initialWeight S α ε M z := by
  have hn := norm_pos_iff.mpr (hp.1 hy).2
  have hn' := norm_pos_iff.mpr (hp.1 hz).2
  have hdist := (edist_le_intrinsicEDist S y z).trans_lt
    (hd.trans_le (ENNReal.ofReal_le_ofReal
      (show cappedRadius S (‖y‖ / 100) y / 16384 ≤ ‖y‖ / 2 by
        linarith only [hn,cappedRadius_le_cap (by positivity : 0 ≤ ‖y‖ / 100) S y])))
  rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff (by positivity),dist_eq_norm] at hdist
  obtain ⟨hl,hu⟩ := abs_lt.mp ((abs_norm_sub_norm_le y z).trans_lt hdist)
  have hyz := log_le_sub_one_of_pos (div_pos hn hn')
  have hzy := log_le_sub_one_of_pos (div_pos hn' hn)
  have hyz' : ‖y‖ / ‖z‖ ≤ 2 := (div_le_iff₀ hn').mpr (by linarith only [hu])
  have hzy' : ‖z‖ / ‖y‖ ≤ 2 := (div_le_iff₀ hn).mpr (by linarith only [hl,hn])
  rw [log_div hn.ne' hn'.ne'] at hyz
  rw [log_div hn'.ne' hn.ne'] at hzy
  have hlog : |logRadius z - logRadius y| ≤ 1 := by
    unfold logRadius
    exact abs_le.mpr ⟨by linarith only [hzy,hzy'],by linarith only [hyz,hyz']⟩
  have hroot : √(1 + (logRadius z - M)^2) ≤ √(1 + (logRadius y - M)^2) + 2 := by
    have hu' := abs_le_sqrt (le_add_of_nonneg_left zero_le_one :
      (logRadius y-M)^2 ≤ 1 + (logRadius y-M)^2)
    have h : √(1 + (logRadius z - M)^2) ≤ 1 + |logRadius z - M| := by
      apply (sqrt_le_left (by positivity)).mpr
      nlinarith only [sq_abs (logRadius z - M),abs_nonneg (logRadius z - M)]
    linarith only [h,abs_sub_le (logRadius z) (logRadius y) M,hu',hlog]
  rw [initialWeight,initialWeight,initialProfile,initialProfile,
    mul_assoc,mul_assoc (initialMass S α ε M)⁻¹,mul_left_comm (exp 3)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hm).le
  rw [rpow_def_of_pos hn,rpow_def_of_pos hn',← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hroot he.1,he.2,ha.2,
    mul_le_mul_of_nonneg_right (show log ‖y‖ - log ‖z‖ ≤ 1 by linarith only [hyz,hyz']) ha.1]

end RemovableSingularityLean.Weights
