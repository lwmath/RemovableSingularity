/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDisks
import RemovableSingularityLean.OneSidedCurvature.TubeBallArea
import RemovableSingularityLean.OneSidedCurvature.TubeBallPacking
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform area under each atom

§6. Use the intrinsic area lower bound on a compact part of
the punctured surface. The radius is measured at the original center.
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

theorem band_disk_area :
    ∃ b : ℝ, 0 < b ∧ ∀ {S : Set E3} {y : E3} {s : ℝ},
      embedded_surface S → proper_in S P₀ → y ∈ S → ‖y‖ ≤ 1 / 2 →
      0 < s → s / 2 ≤ cappedRadius S (‖y‖ / 100) y →
      MeasurableSet (bandDisk S y s) ∧ E (b * s ^ 2) ≤ μ (bandDisk S y s) := by
  obtain ⟨c,hc,ha⟩ := tube_ball_area
  refine ⟨c / 32768 ^ 2,by positivity,?_⟩
  intro S y s hs hp hy hy' hs' hcap
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (hp.1 hy).2
  have hle := hcap.trans (cappedRadius_le_cap (by positivity) S y)
  let r := s / 32768
  have hr : 0 < r := by unfold r; positivity
  have hsub : closedBall y r ⊆ P₀ := by
    intro z hz
    have hz' := mem_closedBall.mp hz
    rw [dist_eq_norm] at hz'
    unfold r at hz'
    refine ⟨mem_ball_zero_iff.mpr ?_,?_⟩
    · linarith only [norm_le_norm_sub_add z y,hz',hle,hy']
    · intro h
      change z = 0 at h
      rw [h,zero_sub,norm_neg] at hz'
      linarith only [hz',hle,hn]
  refine ⟨tube_ball_measurable hs y r,?_⟩
  rw [show c / 32768 ^ 2 * s ^ 2 = c * r ^ 2 by unfold r; ring]
  refine ha hs hy (hp.isCompact_inter (isCompact_closedBall _ _) hsub)
    inter_subset_left ⟨hr,by unfold r; linarith only [hle,hy']⟩ ?_
  intro z hz hz'
  have hd := (edist_le_intrinsicEDist S y z).trans_lt hz'
  rw [edist_comm,edist_dist,ENNReal.ofReal_lt_ofReal_iff hr] at hd
  refine ⟨⟨hz,mem_closedBall.mpr hd.le⟩,?_⟩
  have hhalf : r ≤ cappedRadius S (‖y‖ / 100) y / 2 := by
    unfold r
    linarith only [hcap,hs']
  have hb := gapBaseCurvature_le_of_intrinsicEDist_le_half hs (by positivity) hy hz
    (hz'.le.trans (ENNReal.ofReal_le_ofReal hhalf))
  exact (mul_le_mul_of_nonneg_left hb hr.le).trans (by
    rw [← mul_div_assoc,div_le_iff₀ (cappedRadius_pos hs (by positivity) hy)]
    linarith only [hhalf])

end RemovableSingularityLean.Weights
