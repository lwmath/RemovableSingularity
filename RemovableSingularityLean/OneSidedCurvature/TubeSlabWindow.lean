/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabContraction
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior margins for the contracting cylinders

§4. Each radial decrement is twelve times the scale
in the contraction. Clip the common compact window at one scale
beyond the new disk. Its ten-scale thickening stays in the old tube.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {G : Set E3} {P : E3 → Plane}

theorem tube_slab_window {S K U : Set E3} {p : Plane} {R t : ℝ}
    (hp : LipschitzWith 1 P) (ht : 0 < t)
    (hk : IsCompact K) (hth : cthickening (10 * t) K ⊆ U ∩ ball 0 (1 / 4))
    (hcover : ∀ x ∈ S, P x ∈ ball p (R + 12 * t) → x ∈ K) :
    ∃ J : Set E3, IsCompact J ∧ cthickening (10 * t) J ⊆ U ∩ P ⁻¹' ball p (R + 12 * t) ∧
      cthickening t J ⊆ ball 0 (1 / 4) ∧
      ∀ q ∈ S, P q ∈ ball p R → ∀ y ∈ S, intrinsicEDist S q y < E t → y ∈ J := by
  let J := K ∩ P ⁻¹' closedBall p (R + t)
  have hj : IsCompact J := hk.inter_right (isClosed_closedBall.preimage hp.continuous)
  have hsub := (cthickening_subset_of_subset (10 * t) (show J ⊆ K from inter_subset_left)).trans hth
  have hd (x y : E3) : dist (P x) p ≤ dist x y + dist (P y) p :=
    (dist_triangle _ (P y) _).trans (add_le_add_left (hp.dist_le_mul x y |>.trans_eq
      (by rw [NNReal.coe_one,one_mul])) _)
  refine ⟨J,hj,?_,((cthickening_mono (by linarith only [ht] : t ≤ 10 * t) J).trans
    hsub).trans inter_subset_right,?_⟩
  · intro x hx
    refine ⟨(hsub hx).1,?_⟩
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (by positivity : 0 < 11 * t) (by linarith only [ht]) J hx)
    have hy' : dist (P y) p ≤ R + t := hy.2
    change dist (P x) p < R + 12 * t
    linarith only [hd x y,hxy,hy']
  · intro q _ hq y hy hy'
    have hdist := (edist_le_intrinsicEDist _ _ _).trans_lt hy'
    rw [edist_dist,dist_comm q y,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hdist
    have hu : dist (P y) p < R + t := by linarith only [hd y q,hdist,mem_ball.mp hq]
    exact ⟨hcover y hy (mem_ball.mpr (by linarith only [hu,ht])),hu.le⟩


end RemovableSingularityLean.OneSidedCurvature
