/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Overlap of two starting balls

§5. The balls may use different local radii.
Their overlap puts each center in the direction comparison ball
of the other center.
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

theorem flux_turn_overlap (hsel : FluxTurnSelection S V K H d k P A T)
    {x y : E3} (hx : x ∈ S ∩ V) (hy : y ∈ S ∩ V)
    {c b : ℝ} (hb : b ∈ Ioc (0:ℝ) (1/8)) (hbc : 3*b ≤ c)
    (hover : ∃ z, D S x z ≤ E (b*fluxRadius S P d k x) ∧
      D S y z ≤ E (b*fluxRadius S P d k y)) :
    let s := fluxRadius S P d k
    s y ≤ 2*s x ∧ D S x y ≤ E (3*b*s x) ∧ D S x y ≤ E (c*s x) := by
  intro s
  obtain ⟨z,hx',hy'⟩ := hover
  have hr : 0 ≤ s x := ENNReal.toReal_nonneg
  have ht : 0 ≤ s y := ENNReal.toReal_nonneg
  rw [intrinsicEDist_comm] at hy'
  have he : D S x y ≤ E (b * (s x + s y)) := by
    refine (intrinsicEDist_triangle S x z y).trans ((add_le_add hx' hy').trans_eq ?_)
    rw [mul_add,ENNReal.ofReal_add (mul_nonneg hb.1.le hr) (mul_nonneg hb.1.le ht)]
  have hs : edist (s x) (s y) ≤ E (b * (s x + s y)) :=
    (hsel.2.2.2.2.2.2.2.1 _ hx _ hy).trans he
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hb.1.le (add_nonneg hr ht))] at hs
  have h₂ : s y ≤ 2*s x := by
    linarith only [(abs_le.mp hs).1,mul_le_mul_of_nonneg_right hb.2 (add_nonneg hr ht),hr]
  have h₃ : D S x y ≤ E (3*b*s x) :=
    he.trans (ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_left h₂ hb.1.le]))
  exact ⟨h₂,h₃,h₃.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbc hr))⟩

end RemovableSingularityLean.IntrinsicFlux
