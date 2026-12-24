/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBandCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intrinsic distance from the point above the origin

§6. Lift the radial segment in the parameter disk to the graph.
The slope controls its length independently of the height at the origin.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set
open scoped NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_foot_distance {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {a : ℝ} (ha : 0 < a) (he : ‖e‖ = 1) (hv : tubeWallUnit T c e a i v)
    {x : Plane} (hx : x ∈ ball 0 1) :
    let g := fun z => c + a • (i z + v z • e)
    intrinsicEDist T (g 0) (g x) ≤ ENNReal.ofReal (3 * a * ‖x‖) := by
  intro g
  let L : ℝ≥0 := ⟨a * 3,mul_nonneg ha.le (by norm_num)⟩
  have hg : LipschitzOnWith L g (ball 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have h := (convex_ball (0 : Plane) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (hv.1 p hp).differentiableAt (by decide)) hv.2.1 hz hy
    change dist (c + a • (i y + v y • e)) (c + a • (i z + v z • e)) ≤ a * 3 * dist y z
    rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le,
      dist_eq_norm,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    rw [add_sub_add_comm,← map_sub,← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [i.norm_map,norm_smul,he,mul_one]
    linarith only [h]
  let γ : ℝ → Plane := AffineMap.lineMap 0 x
  have hγ : MapsTo γ (Icc 0 1) (ball 0 1) :=
    (convex_ball _ _).mapsTo_lineMap (mem_ball_self zero_lt_one) hx
  have hlip : LipschitzWith (nndist 0 x) γ := lipschitzWith_lineMap _ _
  have hd := intrinsicEDist_le_of_lipschitzOnWith zero_le_one
    (show MapsTo (g ∘ γ) (Icc 0 1) T from fun _ ht => (hv.2.2 _ (hγ ht)).1)
    (hg.comp hlip.lipschitzOnWith hγ)
  simp only [Function.comp_apply,γ,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,
    NNReal.coe_mul,coe_nndist,dist_zero_left,mul_one] at hd
  rw [mul_comm (3 : ℝ) a]
  exact hd

end RemovableSingularityLean.OneSidedCurvature
