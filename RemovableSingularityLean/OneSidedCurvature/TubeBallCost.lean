/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallPacking
public import RemovableSingularityLean.OneSidedCurvature.TubeBallArea
public import RemovableSingularityLean.OneSidedCurvature.TubeBallTilt
public import RemovableSingularityLean.OneSidedCurvature.TubeRay
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Energy of an intrinsic subball

§4. A pointwise scaled lower bound on a controlled subball
gives a fixed integral cost. The height bound is checked on the
entire larger ball, including a subball with displaced center.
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

theorem tube_ball_cost :
    ∃ a : ℝ, 0 < a ∧ ∀ {S U : Set E3} {e x : E3} {w D : E3 → ℝ} {L τ η t b : ℝ},
      let H := fun y => graphHeight e w y + τ
      let f := tubeTilt S e w
      ‖e‖ = 1 → (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → 0 < t → 0 < b → closedBall x t ⊆ U →
      H x < 2 * t →
      (∃ p ∈ S, ∃ r ∈ Ioc (0 : ℝ) 1, ∀ y ∈ S, intrinsicEDist S p y < E r →
        intrinsicEDist S x y < E t ∧ r * gapBaseCurvature S y ≤ 1 ∧
        b ≤ r ^ 2 * (D y ^ 2 + f y ^ (2 + η) / t ^ 2)) →
      E (a * b) ≤ ∫⁻ y in {y ∈ S | intrinsicEDist S x y < E t},
        tubeRayEnergy H f D t η y ∂μ := by
  obtain ⟨a,ha,ha'⟩ := tube_ball_area
  refine ⟨a,ha,?_⟩
  intro S U e x w D L τ η t b H f he hw hd hm hs hp ht hb hu hx h
  obtain ⟨p,hp',r,hr,hsub⟩ := h
  have hr' := hr.1
  let V := {y ∈ S | intrinsicEDist S p y < E r}
  have hdist (y) (hy : y ∈ V) : ‖y - x‖ ≤ t := by
    have hu' := (edist_le_intrinsicEDist _ _ _).trans (hsub y hy.1 hy.2).1.le
    rwa [edist_comm,edist_dist,ENNReal.ofReal_le_ofReal_iff ht.le,dist_eq_norm] at hu'
  have hyb (y) (hy : y ∈ V) : y ∈ closedBall x t :=
    mem_closedBall.mpr ((dist_eq_norm y x).trans_le (hdist y hy))
  have harea : E (a * r ^ 2) ≤ μ V :=
    ha' hs hp' (hp.isCompact_inter (isCompact_closedBall x t) hu) inter_subset_left hr
      (fun y hy hy' => ⟨⟨hy,hyb y ⟨hy,hy'⟩⟩,(hsub y hy hy').2.1⟩)
  have heq : E (a * b) = E (b / r ^ 2) * E (a * r ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [heq]
  refine (mul_le_mul_right harea _).trans ?_
  rw [← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set (show V ⊆ {y ∈ S | intrinsicEDist S x y < E t}
    from fun y hy => ⟨hy.1,(hsub y hy.1 hy.2).1⟩))
  refine setLIntegral_mono' (tube_ball_measurable hs p r) ?_
  intro y hy
  have hj (z) (hz : z ∈ closedBall x t) :=
    graphHeight_jet_bounds he (hw z (hu hz)) (hd z (hu hz)) (hm z (hu hz))
  have hdiff := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hj z hz).1.differentiableAt (by decide)) (fun z hz => (hj z hz).2.1)
    (mem_closedBall_self ht.le) (hyb y hy)
  rw [Real.norm_eq_abs] at hdiff
  have hlow : H y < 4 * t := by
    unfold H at hx ⊢
    linarith only [(le_abs_self _).trans hdiff,hdist y hy,hx]
  rw [tubeRayEnergy,ite_eq_left hlow]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' (by positivity : 0 < r ^ 2)).mpr
    (hsub y hy.1 hy.2).2.2)

theorem tube_ball_power {δ η t α f : ℝ} (hd : δ ∈ Ioc (0 : ℝ) 1)
    (hη : η ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) (hf : δ / 4 ≤ f) :
    α ^ 2 * (δ / 4) ^ 3 ≤ (α * t) ^ 2 * (f ^ (2 + η) / t ^ 2) := by
  have hd' := hd.1
  have h : (δ / 4) ^ (3 : ℕ) ≤ f ^ (2 + η) := by
    rw [← Real.rpow_natCast]
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hf (by linarith only [hη.1]))
    apply Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith only [hd.2])
    norm_num
    linarith only [hη.2]
  rw [mul_pow,mul_assoc,mul_div_cancel₀ _ (by positivity : t ^ 2 ≠ 0)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)


end RemovableSingularityLean.OneSidedCurvature
