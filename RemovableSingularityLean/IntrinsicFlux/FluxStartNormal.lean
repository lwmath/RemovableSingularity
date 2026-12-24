/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxNearNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparing the starting normals and radii

§5. The starting points are in the same intrinsic
ball. A minimizing segment controls the change of the normal
using the curvature bound at the scale of the first radius.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_start_normal (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hK : K ⊆ ball (0 : E3) (1/4))
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {x y : E3} (hx : x ∈ S ∩ V) (hy : y ∈ S)
    {r δ : ℝ} (hr : 0 < r) (he : fluxRadius S P d k x = r)
    (hδ : δ ∈ Ioc (0:ℝ) (1/8)) (h : D S x y ≤ E (δ*r)) :
    ‖ν x‖ = 1 ∧ ‖ν y‖ = 1 ∧ ‖ν x - ν y‖ ≤ 4*δ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,_,_,hk,hS,hA,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 x hx
  let t := (D S x y).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have heq : D S x y = E t := (ENNReal.ofReal_toReal
    (h.trans_lt ENNReal.ofReal_lt_top).ne).symm
  rw [heq,ENNReal.ofReal_le_ofReal_iff (mul_pos hδ.1 hr).le] at h
  let a := (1/4)*fluxRadius S P d k x
  have ha : t < a := by
    unfold a
    linarith only [h,he,hr,mul_le_mul_of_nonneg_right hδ.2 hr.le]
  have hc (z) (hz : z ∈ S) (hd : D S x z ≤ E a) : gapBaseCurvature S z ≤ 4/r := by
    have hh : a * gapBaseCurvature S z ≤ 1 := hA z hz hd
    unfold a at hh
    rw [he] at hh
    rw [le_div_iff₀ hr]
    linarith only [hh]
  have hsub : closure {z ∈ S | D S x z < E a} ⊆ S ∩ closedBall (0 : E3) (1/2) := by
    intro z hz
    exact ⟨(hS hz).1,ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2)
      (hK (hS hz).2))⟩
  have hn (z) (hz : z ∈ S) (hd : D S x z < E a) : ‖ν z‖ = 1 :=
    ((hν z (hsub (subset_closure ⟨hz,hd⟩))).2.self_of_nhdsWithin hz).1
  refine ⟨hn _ hx.1 ((intrinsicEDist_self hx.1).trans_lt
    (ENNReal.ofReal_pos.mpr (ht.trans_lt ha))),hn _ hy
    (heq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr ha)),?_⟩
  have hn' := flux_near_normal hs hx.1 hy (by positivity : 0 ≤ 4/r) ht ha heq hk hsub hc hν
  exact hn'.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/r)).trans_eq (by field_simp))

end RemovableSingularityLean.IntrinsicFlux
