/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCover
public import RemovableSingularityLean.IntrinsicFlux.FluxDouble
import RemovableSingularityLean.IntrinsicFlux.FluxFrameCover
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.Positivity

/-!
# Recovering each incoming velocity on its selected fan

§5. For an active arrival, the margin at its endpoint
places the center among the contributing centers. Match the entire
geodesic to the selected fan by its initial direction. Its time must
be the last minimizing time since no earlier point is a tie.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open Metric

theorem flux_endpoint_surj {S P U V : Set E3} {k d : ℝ} {x w : E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (hPS : P ⊆ S)
    (hd : 0 < d) (hk : 0 < k) (hm : closedBall x (13/4*d) ⊆ V) :
    let s := fluxRadius S P d k
    let Z := fluxContributing S P V d k
    x ∈ fluxInterface S s →
    (∃ p ∈ P, ∃ u : E3 → ℝ, fluxArrival S d k p u x ∧ s x = u x ∧ gapBaseGradient S u x = w) →
    (∀ p ∈ Z, ∃ (a b : E3) (δ : ℝ), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
      MassFlowOn S (A p) (Ioo (-δ) (2*d)) ∧ (∀ θ, A p (0,θ) = (p,rayDirection a b θ)) ∧
      InjOn (rayDirection a b) (Ioc (-π) π)) →
    (∀ p ∈ Z, let l := k * R S d p / 20
      ∀ θ ∈ Ioc (-π) π,
        (∀ t ∈ Ico 0 (2*d), s (A p (t,θ)).1 = l + t ↔ t ≤ T p θ) ∧
        ∀ t ∈ Ioo 0 (T p θ), (A p (t,θ)).1 ∉ fluxInterface S s) →
    ∃ p ∈ Z, ∃ θ ∈ Ioc (-π) π, A p (T p θ,θ) = (x,w) := by
  rintro s Z hx ⟨p,hp',u,hu,he,hg⟩ hfan hstop
  have hf := (flux_arrival_bound hs hd hk hp' (hPS hp') hu).1.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨ε,t,γ,W,hε,ht,hγ,h0,hx',ht',hw⟩ := hu
  have hD := mass_unit_distance (γ := γ) (V := W) ht.1.le
    (fun r h => hγ r ⟨(neg_lt_zero.mpr hε).trans_le h.1,h.2.trans_lt ht.2⟩)
  rw [h0,hx'] at hD
  have hl : 0 < k * R S d p / 20 := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp')))
    (by norm_num)
  have he' : s x = k * R S d p / 20 + t := he.trans ht'
  have hz : p ∈ Z := by
    refine ⟨hp',x,hx.1,hm,le_antisymm (iInf₂_le p hp') ?_⟩
    have hr : E (s x) = fluxEnvelope S P d k x := ENNReal.ofReal_toReal hf.ne
    rw [← hr,he',ENNReal.ofReal_add hl.le ht.1.le]
    exact add_le_add_right hD _
  obtain ⟨a,b,δ,hδ,ha,hb,hab,hA,hinit,_⟩ := hfan p hz
  obtain ⟨θ,hθ,hmatch⟩ :=
    flux_frame_arrival hs hp ho hd hδ ha hb hab hA hinit hε hγ h0 ht
  rw [hx',← hw,hg] at hmatch
  have hu := hstop p hz θ hθ
  have hle : t ≤ T p θ := (hu.1 t ⟨ht.1.le,ht.2⟩).mp (by rw [hmatch]; exact he')
  have heq : t = T p θ := hle.eq_or_lt.resolve_right fun h =>
    hu.2 t ⟨ht.1,h⟩ (by rw [hmatch]; exact hx)
  exact ⟨p,hz,θ,hθ,by rw [← heq]; exact hmatch⟩

end RemovableSingularityLean.IntrinsicFlux
