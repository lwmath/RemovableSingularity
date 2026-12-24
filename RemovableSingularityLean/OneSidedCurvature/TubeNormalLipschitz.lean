/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalShift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Displacement of two intersections on moving normals

§6. Separate the effect of translation by a fixed
vector from the change of that vector between the two base points.
The term involving the varying height can be absorbed because the
product of the two slope bounds is at most one half.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_lipschitz {u v : Plane → ℝ} {ε γ : ℝ} (hε : ε ≤ 1 / 4)
    (hu : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 u z)
    (hv : ∀ z ∈ ball 0 1, ContDiffAt ℝ 2 v z)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ v z‖ ≤ 2)
    (hp : ∀ z ∈ ball 0 1, ‖gradient u z‖ ≤ 1 / 4)
    (hl : ∀ z ∈ ball 0 1, ∀ y ∈ ball 0 1, ‖gradient u z - gradient u y‖ ≤ 54 * ‖z - y‖)
    (hs : tubeWallSmall (v - u) (3 / 4) γ ε)
    {x y : Plane} (hx : x ∈ ball 0 (1 / 2)) (hy : y ∈ ball 0 (1 / 2))
    {s t : ℝ} (hs' : s ∈ Ioc (0:ℝ) (2 * ε)) (ht' : t ∈ Ioc (0:ℝ) (2 * ε))
    (hxs : v (x - s • gradient u x) = u x + s)
    (hyt : v (y - t • gradient u y) = u y + t) :
    |s - t| ≤ 542 * ε * ‖x - y‖ ∧
    ‖s • gradient u x - t • gradient u y‖ ≤ 244 * ε * ‖x - y‖ := by
  let w := s • gradient u x
  let z := t • gradient u y
  have hsub : ball (0:Plane) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hn {a : ℝ} {p : Plane} (ha : a ∈ Ioc (0:ℝ) (2 * ε)) (hb : p ∈ ball 0 1) :
      ‖a • gradient u p‖ ≤ ε := by
    rw [norm_smul,Real.norm_of_nonneg ha.1.le]
    linarith only [ha.1,ha.2,mul_le_mul_of_nonneg_left (hp _ hb) ha.1.le]
  have hw : ‖w‖ ≤ ε := hn hs' (hsub hx)
  have hz : ‖z‖ ≤ ε := hn ht' (hsub hy)
  have hball (a : Plane) (ha : ‖a‖ ≤ ε) : y - a ∈ ball (0:Plane) 1 :=
    mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by
      linarith only [mem_ball_zero_iff.mp hy,ha,hε]))
  have hfix := tube_normal_shift hε hw hu hv hl hs x hx y hy
  rw [show v (x - w) = u x + s from hxs,add_sub_cancel_left] at hfix
  have hmove := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun p h => (hv p h).differentiableAt (by decide)) hd (hball z hz) (hball w hw)
  rw [Real.norm_eq_abs,show v (y - z) = u y + t from hyt,sub_sub_sub_cancel_left,
    norm_sub_rev z w] at hmove
  have hvertical : |s - t| ≤ 55 * ε * ‖x - y‖ + 2 * ‖w - z‖ := by
    have h := abs_sub_le s (v (y - w) - u y) t
    rw [← sub_add_eq_sub_sub (v (y - w)) (u y) t] at h
    exact h.trans (add_le_add hfix hmove)
  have hhorizontal : ‖w - z‖ ≤ 108 * ε * ‖x - y‖ + |s - t| / 4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub w (s • gradient u y) z).trans ?_
    unfold w z
    rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_of_nonneg hs'.1.le,Real.norm_eq_abs]
    have h₁ := mul_le_mul hs'.2 (hl _ (hsub hx) _ (hsub hy)) (norm_nonneg _)
      (hs'.1.le.trans hs'.2)
    have h₂ := mul_le_mul_of_nonneg_left (hp _ (hsub hy)) (abs_nonneg (s - t))
    linarith only [h₁,h₂]
  change _ ∧ ‖w - z‖ ≤ _
  constructor <;> linarith only [hvertical,hhorizontal,norm_nonneg (w - z),abs_nonneg (s - t)]

end RemovableSingularityLean.OneSidedCurvature
