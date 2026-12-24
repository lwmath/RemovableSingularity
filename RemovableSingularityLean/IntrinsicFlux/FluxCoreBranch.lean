/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strict ray coordinates inside each closed core

§5. The doubled core gives a neighborhood
where the same center uniquely minimizes the cost. Away from the
center the resulting ray time is at most the offset, whereas the
stopping time is at least twice the offset.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature
open scoped Real

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_core_active (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x p : E3} (hx : x ∈ S) (hp : p ∈ P)
    (hdist : intrinsicEDist S p x ≤ E (k * cappedRadius S d p / 20)) :
    ∀ᶠ y in 𝓝[S] x, fluxEnvelope S P d k y = fluxCost S d k p y ∧
      (∀ q ∈ P, q ≠ p → fluxCost S d k p y < fluxCost S d k q y) ∧
      fluxRadius S P d k y = k * cappedRadius S d p / 20 + (intrinsicEDist S p y).toReal := by
  let l := k * cappedRadius S d p / 20
  have hPS : P ⊆ S := hsel.2.1.trans inter_subset_left
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp))) (by norm_num)
  have hlt : intrinsicEDist S p x < E (2*l) := hdist.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two hl)).mpr
      (lt_mul_of_one_lt_left hl one_lt_two))
  filter_upwards [(mass_distance_continuous hs p x hx).eventually (gt_mem_nhds hlt)] with y hy
  obtain ⟨he,hq⟩ := flux_core_unique hs hPS hd hk hsel.2.2.2.1 hp hy.le
  refine ⟨he,hq,?_⟩
  rw [fluxRadius,he,fluxCost,ENNReal.toReal_add ENNReal.ofReal_ne_top
    (hy.trans ENNReal.ofReal_lt_top).ne,ENNReal.toReal_ofReal hl.le]

theorem flux_core_branch (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x : E3} (hx : x ∈ S) (hbuf : closedBall x (13/4*d) ⊆ V)
    (hnot : x ∉ fluxOmega S P d k) (hne : x ∉ P) :
    ∃ p ∈ fluxContributing S P V d k, ∃ θ ∈ Ioc (-π) π, ∃ t ∈ Ioo 0 (T p θ),
      (A p (t,θ)).1 = x ∧ t ≤ k * cappedRadius S d p / 20 ∧
        intrinsicEDist S p x = E t := by
  have h : ¬ ∀ p ∈ P, E (k * cappedRadius S d p / 20) < intrinsicEDist S p x :=
    fun hu => hnot ⟨hx,hu⟩
  push Not at h
  obtain ⟨p,hp,hdist⟩ := h
  have he := ((flux_core_active hs hd hk hsel hx hp hdist).self_of_nhdsWithin hx).1
  have hc : p ∈ fluxContributing S P V d k := ⟨hp,x,hx,hbuf,he⟩
  have hV : x ∈ S ∩ V := ⟨hx,hbuf (mem_closedBall_self (by positivity))⟩
  have hb := hsel.2.2.2.2.2.2.1 x hV
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hc
  obtain ⟨t,ht,θ,hθ,hy,hD⟩ := hfan.2.1 x (ne_of_mem_of_not_mem hp hne).symm he hb.1
    hb.2.2.2.2
  have hl : 0 < k * cappedRadius S d p / 20 :=
    div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp).1)) (by norm_num)
  have hle := (ENNReal.ofReal_le_ofReal_iff hl.le).mp (hD.symm.trans_le hdist)
  have hT := (hfan.2.2.2.2 θ hθ).1.1
  exact ⟨p,hc,θ,hθ,t,⟨ht.1,hle.trans_lt ((lt_mul_of_one_lt_left hl one_lt_two).trans_le hT)⟩,
    hy,hle,hD⟩

end RemovableSingularityLean.IntrinsicFlux
