/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Room around a retained radial point

§5. Outside the doubled cores an intrinsic ball
of radius s/4 misses every core. Keep the first half of each
minimizing ray so that it still minimizes a short way ahead.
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

/-- Exterior points lying on the first half of a selected minimizing ray. -/
@[expose] def fluxEarly (S P V : Set E3) (d k : ℝ) (A : E3 → Q → E3 × E3)
    (T : E3 → ℝ → ℝ) : Set E3 :=
  {x | ∃ p ∈ fluxContributing S P V d k, ∃ q ∈ fluxParams S P d k p (A p),
    q.1 ≤ T p q.2 / 2 ∧ (A p q).1 = x}

/-- The retained part of the minimizing rays, before imposing the turn bound. -/
@[expose] def fluxRetained (S P V : Set E3) (d k : ℝ) (A : E3 → Q → E3 × E3)
    (T : E3 → ℝ → ℝ) : Set E3 :=
  fluxEarly S P V d k A T ∩ fluxOmega S P d (2*k)

theorem flux_retained_exterior {x y : E3} (hx : x ∈ fluxOmega S P d (2*k))
    (hy : y ∈ S) (hk : 0 < k)
    (hxy : D S x y ≤ E (fluxRadius S P d k x / 4)) : y ∈ fluxOmega S P d k := by
  refine ⟨hy,fun p hp => ?_⟩
  let l := k * R S d p / 20
  let r := fluxRadius S P d k x
  have hl : 0 ≤ l := div_nonneg (mul_nonneg hk.le ENNReal.toReal_nonneg) (by norm_num)
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  by_contra! h
  have hd : D S p x ≤ E (l + r/4) := by
    rw [ENNReal.ofReal_add hl (by positivity)]
    rw [intrinsicEDist_comm S x y] at hxy
    exact (intrinsicEDist_triangle S p y x).trans (add_le_add h hxy)
  have he : fluxEnvelope S P d k x ≤ E (l + (l + r/4)) := by
    rw [ENNReal.ofReal_add hl (by positivity)]
    exact (iInf₂_le p hp).trans (add_le_add_right hd (E l))
  have hr' : r ≤ l + (l + r/4) := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  apply (hx.2 p hp).not_ge
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show 2*k * R S d p / 20 = 2*l by dsimp [l]; ring]
  linarith only [hl,hr']

end RemovableSingularityLean.IntrinsicFlux
