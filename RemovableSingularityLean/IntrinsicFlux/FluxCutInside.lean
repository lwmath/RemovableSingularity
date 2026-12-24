/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDomain
public import RemovableSingularityLean.OneSidedCurvature.TubeCutDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The closed cutoff region lies in the return domain

§5. Cap the distance at one so that it is real even on
unreachable components. At the support boundary we still have
a strict margin in an intrinsic starting ball.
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


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {b : ℝ}

theorem flux_cut_inside (hsel : FluxTurnSelection S V K H d k P A T)
    (hY : Y ⊆ S ∩ V) (hb : b ∈ Ioc (0:ℝ) (1/8))
    {p : E3} (hp : p ∈ S ∩ V)
    (h : tubeCutDistance S Y 1 p ≤ b * fluxRadius S P d k p / 4) :
    p ∈ fluxTurnDomain S Y (fluxRadius S P d k) b := by
  let s := fluxRadius S P d k
  obtain ⟨_,_,_,_,_,_,_,hl,_,hr,_⟩ := hsel
  obtain ⟨hpos,hcap,_⟩ := (hr b ⟨hb.1,by linarith only [hb.2]⟩).2 p hp
  change 0 < b * s p at hpos
  change b * s p ≤ 1 at hcap
  have hd : tubeCutDistance S Y 1 p < b*s p / 2 := by
    change tubeCutDistance S Y 1 p ≤ b*s p / 4 at h
    linarith only [h,hpos]
  obtain ⟨x,hx,hx'⟩ := ((tube_cut_distance zero_le_one).2.2
    (by linarith only [hcap] : b*s p / 2 ≤ 1) p).mp hd
  have hdiff := (hl x (hY hx) p hp).trans_lt hx'
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at hdiff
  change |s x - s p| < b*s p / 2 at hdiff
  have hs : 0 ≤ s p := ENNReal.toReal_nonneg
  have hhalf : s p / 2 < s x := by
    linarith only [(abs_lt.mp hdiff).1,mul_le_mul_of_nonneg_right hb.2 hs,hs]
  refine ⟨hp.1,x,hx,hx'.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hhalf.le hb.1.le

end RemovableSingularityLean.IntrinsicFlux
