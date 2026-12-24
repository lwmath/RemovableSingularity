/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith

/-!
# Intrinsic distance to the weighted centers

§5. Keep the minimum in extended lengths until a nearby
center has been produced. In particular an unreachable center cannot
artificially lower the radius.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S P : Set E3} {d k : ℝ} {x y : E3}

/-- The shifted distance of a single center, with the offset of §5. -/
@[expose] noncomputable def fluxCost (S : Set E3) (d k : ℝ) (p x : E3) : ℝ≥0∞ :=
  E (k * R S d p / 20) + D S p x

/-- The lower envelope, infinite on components with no reachable center. -/
@[expose] noncomputable def fluxEnvelope (S P : Set E3) (d k : ℝ) (x : E3) : ℝ≥0∞ :=
  ⨅ p ∈ P, fluxCost S d k p x

theorem flux_envelope_step (S P : Set E3) (d k : ℝ) (x y : E3) :
    fluxEnvelope S P d k x ≤ fluxEnvelope S P d k y + D S y x := by
  rw [fluxEnvelope, fluxEnvelope, ENNReal.iInf₂_add]
  refine le_iInf₂ fun p hp => (iInf₂_le p hp).trans ?_
  unfold fluxCost
  rw [add_assoc]
  exact add_le_add_right (intrinsicEDist_triangle S p y x) _

theorem flux_radius_step (S : Set E3) (d : ℝ) {x y : E3} {t : ℝ} (ht : 0 ≤ t)
    (h : D S x y ≤ E t) : R S d x ≤ t + R S d y := by
  have ha := (edist_cappedRadius_le S d x y).trans h
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff ht] at ha
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) ha)

theorem flux_envelope_lower (S P : Set E3) (d : ℝ) (hk : 0 < k) (hk' : k < 1 / 10)
    (x : E3) : E (k * R S d x / 20) ≤ fluxEnvelope S P d k x := by
  refine le_iInf₂ fun p _ => ?_
  unfold fluxCost
  by_cases h : D S p x = ⊤
  · rw [h, add_top]
    exact le_top
  let t := (D S p x).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have he : E t = D S p x := ENNReal.ofReal_toReal h
  have hr := flux_radius_step S d (x := x) (y := p) ht
    ((intrinsicEDist_comm S x p).trans_le he.ge)
  have hp : 0 ≤ R S d p := ENNReal.toReal_nonneg
  rw [← he, ← ENNReal.ofReal_add (by positivity) ht]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left hr hk.le,
    mul_le_mul_of_nonneg_right (show k ≤ 20 by linarith only [hk']) ht]

end RemovableSingularityLean.IntrinsicFlux
