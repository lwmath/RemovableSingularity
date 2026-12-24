/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCover
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
import Mathlib.Tactic.Linarith

/-!
# Approaching the core circle from the exterior

§5. Along each contributing ray there is a
nonempty interval immediately after the inner endpoint. Up to twice
the core radius this interval misses every other closed core.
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


theorem flux_circle_exterior {S P : Set E3} {p : E3} {d k δ θ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : (A (0,θ)).1 = p) :
    let l := k * R S d p / 20
    let γ := fun t => (A (t,θ)).1
    2*l < 2*d →
    (∀ t ∈ Icc l (2*l), fluxRadius S P d k (γ t) = l + t) →
    γ l ∈ closure (fluxOmega S P d k) ∧ γ l ∉ fluxOmega S P d k := by
  intro l γ hsmall hmin
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp))) (by norm_num)
  have hl' : l < 2*l := by linarith only [hl]
  have hi (t) (h : t ∈ Icc l (2*l)) : t ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans (hl.trans_le h.1),h.2.trans_lt hsmall⟩
  have hc (t) (h : t ∈ Icc l (2*l)) : D S p (γ t) = E t := by
    have hr : (fluxEnvelope S P d k (γ t)).toReal = l + t := hmin t h
    have hf : fluxEnvelope S P d k (γ t) ≠ ⊤ := by
      intro he
      rw [he,ENNReal.toReal_top] at hr
      exact (add_pos hl (hl.trans_le h.1)).ne hr
    have he := (ENNReal.ofReal_toReal hf).symm.trans (congrArg E hr)
    have ht := hl.le.trans h.1
    exact (flux_prefix hs hPS hp hk hδ hA ⟨ht,h.2.trans_lt hsmall⟩ h0 he
      t (right_mem_Icc.mpr ht)).1
  have he (t) (h : t ∈ Ioo l (2*l)) : γ t ∈ fluxOmega S P d k := by
    have ha := hc t (Ioo_subset_Icc_self h)
    refine ⟨(hA t (hi t (Ioo_subset_Icc_self h)) θ).1.1,?_⟩
    intro q hq
    by_cases hqp : q = p
    · subst q
      rw [ha]
      exact (ENNReal.ofReal_lt_ofReal_iff (hl.trans h.1)).mpr h.1
    by_contra! hle
    have hq' := mul_pos hk (cappedRadius_pos hs hd (hPS hq))
    have hq2 := hle.trans (ENNReal.ofReal_le_ofReal (show k * R S d q / 20 ≤
        2 * (k * R S d q / 20) by linarith only [hq']))
    have hx := flux_core_unique hs hPS hd hk hsep hp
      (ha.trans_le (ENNReal.ofReal_le_ofReal h.2.le))
    have hy := flux_core_unique hs hPS hd hk hsep hq hq2
    exact (hx.2 q hq hqp).ne (hx.1.symm.trans hy.1)
  have hll := left_mem_Icc.mpr hl'.le
  refine ⟨?_,fun h => (h.2 p hp).ne (hc l hll).symm⟩
  have hh : ContinuousAt γ l := (hA.position (hi l hll) θ).2.1.continuousAt
  have hm : ∀ᶠ t in 𝓝[>] l, γ t ∈ fluxOmega S P d k := by
    filter_upwards [Ioo_mem_nhdsGT hl'] with t ht
    exact he t ht
  exact mem_closure_of_tendsto (hh.mono_left nhdsWithin_le_nhds) hm

end RemovableSingularityLean.IntrinsicFlux
