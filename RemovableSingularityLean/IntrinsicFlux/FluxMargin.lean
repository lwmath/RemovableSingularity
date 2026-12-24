/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCells
import Mathlib.Tactic.Linarith

/-!
# Comparison margin at contributing centers

§5. Enlarge the support by 13d/4 inside the first window.
Only centers attaining the support minimum need a 2d comparison ball.
There is no such requirement on all selected centers.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Metric

theorem flux_margin {S P V : Set E3} {p x : E3} {d k : ℝ} (hd : 0 < d)
    (hx : x ∈ S) (hv : closedBall x (13/4*d) ⊆ V)
    (hb : ∀ y ∈ S ∩ V, fluxEnvelope S P d k y < ⊤ ∧ fluxRadius S P d k y ≤ 5/4 * R S d y)
    (he : fluxEnvelope S P d k x = fluxCost S d k p x) :
    closedBall p (2*d) ⊆ V := by
  obtain ⟨hf,hr⟩ := hb x ⟨hx,hv (mem_closedBall_self (by positivity))⟩
  have hh : edist p x ≤ E (5/4*d) := by
    refine (edist_le_intrinsicEDist S p x).trans ?_
    have hu := ENNReal.ofReal_le_ofReal (hr.trans
      (mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.le S x) (by norm_num)))
    rw [fluxRadius, ENNReal.ofReal_toReal hf.ne, he] at hu
    exact (le_add_of_nonneg_left bot_le).trans hu
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  intro y hy
  exact hv (mem_closedBall.mpr ((dist_triangle y p x).trans
    (by linarith only [mem_closedBall.mp hy,hh])))

end RemovableSingularityLean.IntrinsicFlux
