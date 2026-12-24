/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-!
# Room for shifts from the support

§5. A nonzero point within distance d of the center
puts the center in the comparison window. The radius bound there
leaves room for two turns and the comparison ball of radius 13d/4.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric
open scoped Real

local notation "Q" => ℝ × ℝ

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {f : E3 → ℝ}

theorem flux_shift_margin (hd : 0 < d) (hsel : FluxTurnSelection S V K H d k P A T)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    ∀ x ∈ closure {y ∈ S | f y ≠ 0}, x ∈ S →
      closedBall x (4*π*fluxRadius S P d k x + 13/4*d) ⊆ V := by
  intro x hx hS
  obtain ⟨y,⟨hy,hne⟩,hxy⟩ := Metric.mem_closure_iff.mp hx d hd
  have hV := hf y hy hne
  have hxV : x ∈ V := hV (mem_closedBall.mpr (by linarith only [hxy,hd]))
  obtain ⟨_,_,_,_,_,_,hr,_⟩ := hsel
  have hs := (hr x ⟨hS,hxV⟩).2.2.2.2
  have hπ := mul_lt_mul_of_pos_right Real.pi_lt_d2 hd
  have hlen := mul_lt_mul_of_pos_left hs Real.pi_pos
  intro z hz
  refine hV (mem_closedBall.mpr ((dist_triangle z x y).trans ?_))
  linarith only [mem_closedBall.mp hz,hxy,hlen,hπ,hd]

theorem flux_shift_margin_one (hd : 0 < d) (hsel : FluxTurnSelection S V K H d k P A T)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    ∀ x ∈ closure {y ∈ S | f y ≠ 0}, x ∈ S →
      closedBall x (2*π*fluxRadius S P d k x + 13/4*d) ⊆ V := by
  intro x hx hS
  refine Subset.trans (closedBall_subset_closedBall ?_) (flux_shift_margin hd hsel hf x hx hS)
  have hs : 0 ≤ fluxRadius S P d k x := ENNReal.toReal_nonneg
  linarith only [mul_nonneg Real.pi_pos.le hs]

end RemovableSingularityLean.IntrinsicFlux
