/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intrinsic length of the joining segment

§5. The endpoints of the two short segments have
radius difference at least twice their length minus the starting
separation. Both endpoints remain in the comparison region.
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

theorem flux_direction_inside (hd : 0 < d)
    (hsel : FluxTurnSelection S V K H d k P A T) {x y : E3} (hx : x ∈ S)
    (hm : closedBall x (6*d) ⊆ V) (hy : y ∈ S)
    (h : D S x y ≤ E (fluxRadius S P d k x / 4)) : y ∈ S ∩ V := by
  obtain ⟨_,_,_,_,_,_,hb,_⟩ := hsel
  have hr := (hb x ⟨hx,hm (mem_closedBall_self (by positivity))⟩).2.2.2.2
  have he := (edist_le_intrinsicEDist _ _ _).trans (h.trans
    (ENNReal.ofReal_le_ofReal (show fluxRadius S P d k x / 4 ≤ 6*d by linarith only [hr,hd])))
  rw [edist_dist,dist_comm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  exact ⟨hy,hm (mem_closedBall.mpr he)⟩

theorem flux_direction_length (hd : 0 < d)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x y p q : E3} (hx : x ∈ S ∩ V) (hy : y ∈ S ∩ V)
    (hm : closedBall x (6*d) ⊆ V) (hp : p ∈ S) (hq : q ∈ S)
    {u b : ℝ} (hu : 0 < u) (hb : b ∈ Ioc (0:ℝ) 1) (hur : 3*u ≤ fluxRadius S P d k x / 4)
    (hxy : D S x y ≤ E (b*u)) (hxp : D S x p ≤ E u) (hyq : D S y q ≤ E u)
    (hep : fluxRadius S P d k p = fluxRadius S P d k x + u)
    (heq : fluxRadius S P d k q = fluxRadius S P d k y - u) :
    p ∈ S ∩ V ∧ ∃ t ∈ Icc 0 (3*u), D S p q = E t ∧ 2*u - b*u ≤ t := by
  have hb' := mul_le_of_le_one_left hu.le hb.2
  have hpu := flux_direction_inside hd hsel hx.1 hm hp
    (hxp.trans (ENNReal.ofReal_le_ofReal (by linarith only [hu,hur])))
  have hxq : D S x q ≤ E (2*u) := by
    refine (intrinsicEDist_triangle S x y q).trans ((add_le_add hxy hyq).trans ?_)
    rw [← ENNReal.ofReal_add (mul_pos hb.1 hu).le hu.le]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hb'])
  have hqu := flux_direction_inside hd hsel hx.1 hm hq
    (hxq.trans (ENNReal.ofReal_le_ofReal (by linarith only [hu,hur])))
  have hdist : D S p q ≤ E (3*u) := by
    rw [intrinsicEDist_comm] at hxp
    refine (intrinsicEDist_triangle S p x q).trans ((add_le_add hxp hxq).trans ?_)
    rw [← ENNReal.ofReal_add hu.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let t := (D S p q).toReal
  have he : D S p q = E t := (ENNReal.ofReal_toReal
    (hdist.trans_lt ENNReal.ofReal_lt_top).ne).symm
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  rw [he,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdist
  obtain ⟨_,_,_,_,_,_,_,hlip,_⟩ := hsel
  have h₁ := (hlip _ hpu _ hqu).trans he.le
  have h₂ := (hlip _ hy _ hx).trans ((intrinsicEDist_comm S y x).trans_le hxy)
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff ht] at h₁
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (mul_pos hb.1 hu).le] at h₂
  exact ⟨hpu,t,⟨ht,hdist⟩,he,by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,hep,heq]⟩

end RemovableSingularityLean.IntrinsicFlux
