/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusRadius
public import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith

/-!
# Continuity of the relative curvature radius

§6. On the punctured unit ball the variable cap can be
applied after capping at one. Both entries of the resulting minimum
are Lipschitz for the intrinsic distance.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric OneSidedCurvature

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

private theorem initial_radius_min {S : Set E3} (hp : proper_in S P₀) {x : E3} (hx : x ∈ S) :
    cappedRadius S (‖x‖ / 100) x = min (‖x‖ / 100) (cappedRadius S 1 x) := by
  have hc : ‖x‖ / 100 ≤ 1 := by linarith only [mem_ball_zero_iff.mp (hp.1 hx).1]
  apply (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg
    (le_min (div_nonneg (norm_nonneg _) (by norm_num)) ENNReal.toReal_nonneg)).mp
  change ENNReal.ofReal (cappedRadius S (‖x‖ / 100) x) =
    ENNReal.ofReal (min (‖x‖ / 100) (cappedRadius S 1 x))
  rw [ENNReal.ofReal_min, ofReal_cappedRadius, ofReal_cappedRadius,
    ← min_assoc, min_eq_left (ENNReal.ofReal_le_ofReal hc)]

theorem initial_radius_continuous {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀) :
    ContinuousOn (relativeCurvatureRadius S) S := by
  have hc : ContinuousOn (fun x => cappedRadius S (‖x‖ / 100) x) S := by
    refine ((continuous_norm.continuousOn.div_const 100).inf (mass_radius_continuous hs 1)).congr ?_
    exact fun _ hx => initial_radius_min hp hx
  exact hc.div continuous_norm.continuousOn (fun _ hx => norm_ne_zero_iff.mpr (hp.1 hx).2)

theorem initial_radius_lipschitz {S : Set E3} (hp : proper_in S P₀) {x y : E3}
    (hx : x ∈ S) (hy : y ∈ S) :
    edist (cappedRadius S (‖x‖ / 100) x) (cappedRadius S (‖y‖ / 100) y) ≤
      intrinsicEDist S x y := by
  rw [initial_radius_min hp hx, initial_radius_min hp hy, edist_dist, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal (abs_min_sub_min_le_max _ _ _ _)).trans ?_
  rw [ENNReal.ofReal_max]
  refine max_le ?_ ?_
  · refine le_trans ?_ (edist_le_intrinsicEDist S x y)
    rw [edist_dist, dist_eq_norm, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    exact ENNReal.ofReal_le_ofReal ((div_le_self (abs_nonneg _) (by norm_num)).trans
      (abs_norm_sub_norm_le x y))
  · simpa only [edist_dist, Real.dist_eq] using edist_cappedRadius_le S 1 x y

end RemovableSingularityLean.Weights
