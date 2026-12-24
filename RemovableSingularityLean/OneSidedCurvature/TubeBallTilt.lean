/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallGradient
public import RemovableSingularityLean.OneSidedCurvature.Radius
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Persistence of tilt at a controlled curvature scale

§4. A uniform fraction of the intrinsic ball still has
tilt at least one quarter of the threshold. Compare the tangent
planes without choosing a continuous normal field.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1

theorem tube_ball_tilt {S U : Set E3} {e x : E3} {w : E3 → ℝ} {L δ α t : ℝ}
    (he : ‖e‖ = 1) (hw : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hd : ∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1)
    (hm : ∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L)
    (hs : embedded_surface S) (hx : x ∈ S) (hxu : closedBall x t ⊆ U)
    (hL : 0 ≤ L) (hδ : 0 < δ) (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) (ha' : 10 * α ≤ (δ / 16) ^ 2)
    (ham : L * α ≤ δ / 4) (hx' : δ ≤ tubeTilt S e w x)
    (hr : t / 2 ≤ cappedRadius S t x) (y : E3) (hy : y ∈ S)
    (hxy : intrinsicEDist S x y < E (α * t)) :
    intrinsicEDist S x y < E t ∧ α * t * gapBaseCurvature S y ≤ 1 ∧
      δ / 4 ≤ tubeTilt S e w y := by
  let h := graphHeight e w
  have ht' := ht.1
  have ha₀ := ha.1
  have hat := mul_le_mul_of_nonneg_right ha.2 ht'.le
  have hat' : α * t ≤ t := by linarith only [hat,ht']
  have hcurv (z) (hz : z ∈ S) (hz' : intrinsicEDist S x z < E (α * t)) :
      gapBaseCurvature S z ≤ 4 / t := by
    refine (gapBaseCurvature_le_of_intrinsicEDist_le_half hs ht' hx hz
      (hz'.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hat,hr])))).trans ?_
    have hp := cappedRadius_pos hs ht' hx
    rw [div_le_div_iff₀ hp ht']
    linarith only [hr]
  refine ⟨hxy.trans_le (ENNReal.ofReal_le_ofReal hat'),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (hcurv y hy hxy) (by positivity)).trans ?_
    field_simp
    linarith only [ha.2]
  have hc : 2 * (1 - tangentCosine S (gapBaseNormal S x x) y) ≤ (δ / 16) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (tangentCosine_intrinsic hs hx
      (by positivity : 0 ≤ 4 / t) hcurv hxy) zero_le_two).trans (le_trans ?_ ha')
    rw [show (4 / t + 1) * (α * t) = 4 * α + α * t by field_simp]
    linarith only [mul_le_of_le_one_right ha₀.le ht.2]
  have hdxy := (edist_le_intrinsicEDist _ _ _).trans_lt hxy
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hdxy
  have hxb := mem_closedBall_self (x := x) ht'.le
  have hyb : y ∈ closedBall x t := mem_closedBall.mpr ((dist_comm y x).le.trans
    (hdxy.le.trans hat'))
  have hj (z) (hz : z ∈ closedBall x t) := tube_height_jet he hw hd hm (hxu hz)
  have hgrad (z) (hz : z ∈ closedBall x t) : DifferentiableAt ℝ (gradient h) z :=
    (toDual ℝ E3).symm.toContinuousLinearMap.hasFDerivAt.differentiableAt.comp z
      (((hj z hz).1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
  have hmvt := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le hgrad
    (fun z hz => (hj z hz).2.2.1) hyb hxb
  have hdiff : ‖gradient h x - gradient h y‖ ≤ δ / 4 := by
    refine hmvt.trans ((mul_le_mul_of_nonneg_left
      ((dist_eq_norm x y).symm.le.trans hdxy.le) hL).trans ?_)
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) ht.2).trans ham
  obtain ⟨hcx,hgx,_⟩ := hj x hxb
  obtain ⟨hcy,hgy,_⟩ := hj y hyb
  have hcmp := tube_ball_gradient hs hx hy (hcx.differentiableAt (by decide))
    (hcy.differentiableAt (by decide)) hgx.2 (by positivity) hc
  unfold tubeTilt at hx' ⊢
  apply (le_div_iff₀ (zero_lt_one.trans_le hgy.1)).mpr
  have hxl := (le_div_iff₀ (zero_lt_one.trans_le hgx.1)).mp hx'
  change ‖gradient (graphHeight e w) x - gradient (graphHeight e w) y‖ ≤ δ / 4 at hdiff
  linarith only [hxl,hcmp,hdiff,mul_le_mul_of_nonneg_left hgx.1 hδ.le,
    mul_le_mul_of_nonneg_left hgy.2 hδ.le]


end RemovableSingularityLean.OneSidedCurvature
