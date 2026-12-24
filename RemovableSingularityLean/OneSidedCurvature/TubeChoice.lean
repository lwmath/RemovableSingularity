/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightDefect
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Sign selection at perpendicular normals

§4. The smaller of the two allowed values at a tie makes the
defect lower semicontinuous in local continuous shape data.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal

variable {S : Set E3} {x : E3}

theorem tube_choice_lsc {t a b : E3 → ℝ} (ht : ContinuousWithinAt t S x)
    (ha : ContinuousWithinAt a S x) (hb : ContinuousWithinAt b S x) :
    LowerSemicontinuousWithinAt (fun y => tubeChoice (t y) (a y) (b y)) S x := by
  intro r hr
  change r < tubeChoice (t x) (a x) (b x) at hr
  rcases lt_trichotomy 0 (t x) with h|h|h
  · rw [tubeChoice,ite_eq_left h] at hr
    filter_upwards [ht.eventually (lt_mem_nhds h),ha.eventually (lt_mem_nhds hr)] with y hy hy'
    simpa only [tubeChoice,ite_eq_left (show 0 < t y from hy)] using hy'
  · simp only [tubeChoice,← h,lt_self_iff_false,ite_false,lt_min_iff] at hr
    filter_upwards [ha.eventually (lt_mem_nhds hr.1),hb.eventually (lt_mem_nhds hr.2)]
      with y hya hyb
    change r < tubeChoice (t y) (a y) (b y)
    rcases tube_choice_cases (t y) (a y) (b y) with hy|hy
    · rwa [hy.2]
    rwa [hy.2]
  rw [tubeChoice,ite_eq_right h.not_gt,ite_eq_left h] at hr
  filter_upwards [ht.eventually (gt_mem_nhds h),hb.eventually (lt_mem_nhds hr)] with y hy hy'
  have hy₀ : t y < 0 := hy
  simpa only [tubeChoice,ite_eq_right hy₀.not_gt,ite_eq_left hy₀] using hy'

theorem tube_distance_continuous {A B : E3 → E3 →L[ℝ] E3}
    (ha : ContinuousWithinAt A S x) (hb : ContinuousWithinAt B S x) (σ : ℝ) :
    ContinuousWithinAt (fun y => tubeDistance (A y) (B y) σ) S x := by
  unfold tubeDistance
  apply ContinuousWithinAt.sqrt
  have hv (v : E3) : ContinuousWithinAt (fun y => ‖A y v - σ • B y v‖ ^ 2) S x :=
    by
      have hv : ContinuousWithinAt (fun _ : E3 => v) S x := continuousWithinAt_const
      have hσ : ContinuousWithinAt (fun _ : E3 => σ) S x := continuousWithinAt_const
      have hi := (ha.clm_apply hv).sub (hσ.smul (hb.clm_apply hv))
      exact hi.norm.pow 2
  simp only [Fin.sum_univ_three]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  exact ((hv (b 0)).add (hv (b 1))).add (hv (b 2))

end RemovableSingularityLean.OneSidedCurvature
