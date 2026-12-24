/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEnvelope
import Mathlib.Tactic.Linarith

/-!
# Comparison from a nearby curvature center

§5. The contact identity at z absorbs both the trip
to z and the cost of switching to the selected center p.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S P : Set E3} {d k : ℝ} {x z p : E3}

/-- An overlapping center costs at most a quarter of the radius in excess
of the optimal contact cost. The cap estimate also keeps the paper's k. -/
theorem flux_envelope_upper (hs : embedded_surface S) (hd : 0 < d)
    (hk : 0 < k) (hk' : k < 1 / 10) (hz : z ∈ S) (hp : p ∈ P) (hps : p ∈ S)
    (he : D S x z + E (R S d z) = E (R S d x))
    (hm : D S z p < E (k * R S d z + k * R S d p)) :
    fluxEnvelope S P d k x ≤ E (5 / 4 * R S d x) ∧
      fluxEnvelope S P d k x ≤ E ((1 + 2*k + k/20) * d) := by
  have hrz := cappedRadius_pos hs hd hz
  have hrp := cappedRadius_pos hs hd hps
  have hn : D S x z ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (le_add_of_nonneg_right bot_le) (he.trans_lt ENNReal.ofReal_lt_top))
  let t := (D S x z).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have het : E t = D S x z := ENNReal.ofReal_toReal hn
  have hxr : t + R S d z = R S d x := by
    rw [← het, ← ENNReal.ofReal_add ht hrz.le] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) ENNReal.toReal_nonneg).mp he
  have hc : R S d p ≤ k * R S d z + k * R S d p + R S d z :=
    flux_radius_step S d (by positivity) ((intrinsicEDist_comm S p z).trans_le hm.le)
  have he' : fluxEnvelope S P d k x ≤
      E (k * R S d p / 20 + (k * R S d z + k * R S d p + t)) := by
    refine (iInf₂_le p hp).trans ?_
    unfold fluxCost
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) ht, het]
    apply add_le_add_right
    refine (intrinsicEDist_triangle S p z x).trans ?_
    rw [intrinsicEDist_comm S p z, intrinsicEDist_comm S z x]
    exact add_le_add_left hm.le _
  have kp := mul_le_mul_of_nonneg_right hk'.le hrp.le
  have kz := mul_le_mul_of_nonneg_right hk'.le hrz.le
  constructor
  · apply he'.trans
    apply ENNReal.ofReal_le_ofReal
    linarith only [hc, kp, kz, hxr, ht, hrz]
  · apply he'.trans
    apply ENNReal.ofReal_le_ofReal
    linarith only [cappedRadius_le_cap hd.le S x, hxr, hrz,
      mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.le S z) hk.le,
      mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.le S p) hk.le]

end RemovableSingularityLean.IntrinsicFlux
