/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCells
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.Linarith

/-!
# Intrinsic directions at a cell interface

§5. Define the incoming directions independently of any
chosen local branch family. A geodesic realizing the shifted radius
at a point realizes it all the way back to its center.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

/-- Terminal velocities of local unit geodesics on which the radius
increases at unit speed up to the point. -/
@[expose] def fluxIncoming (S : Set E3) (s : E3 → ℝ) (x : E3) : Set E3 :=
  {v | ∃ γ V : ℝ → E3, γ 0 = x ∧ V 0 = v ∧ (∀ᶠ t in 𝓝 0, MassUnitAt S γ V t) ∧
    ∀ᶠ t in 𝓝[<] (0 : ℝ), s (γ t) = s x + t}

theorem flux_arrival_incoming {S P : Set E3} {p x : E3} {u : E3 → ℝ} {d k : ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k) (hp : p ∈ P) (hps : p ∈ S)
    (hu : fluxArrival S d k p u x) (he : fluxRadius S P d k x = u x) :
    G S u x ∈ fluxIncoming S (fluxRadius S P d k) x := by
  have hf := (flux_arrival_bound hs hd hk hp hps hu).1.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨δ,T,γ,V,hδ,hT,hγ,h0,hx,hv,hg⟩ := hu
  let c := k * R S d p / 20
  have hc : 0 < c := div_pos (mul_pos hk (cappedRadius_pos hs hd hps)) (by norm_num)
  have he' : E (c + T) = fluxEnvelope S P d k x := by
    rw [← show fluxRadius S P d k x = c + T from he.trans hv,fluxRadius,ENNReal.ofReal_toReal hf.ne]
  have hi (t : ℝ) (h : t ∈ Icc 0 T) : MassUnitAt S γ V t :=
    hγ t ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt hT.2⟩
  have hseg (t : ℝ) (ht : t ∈ Icc 0 T) :
      fluxRadius S P d k (γ t) = c + t := by
    have hu := mass_unit_distance ht.1 (fun s h => hi s ⟨h.1,h.2.trans ht.2⟩)
    rw [h0] at hu
    have hb : D S (γ t) x ≤ E (T - t) := by
      have hh := mass_unit_distance (γ := fun r => γ (r - -t)) (V := fun r => V (r - -t))
        (sub_nonneg.mpr ht.2) (fun s h => MassUnitAt.shift (hi _ ⟨by linarith only [h.1,ht.1],
          by linarith only [h.2]⟩))
      simpa only [sub_neg_eq_add,zero_add,sub_add_cancel,hx] using hh
    have heq : fluxEnvelope S P d k (γ t) = E (c + t) := by
      refine le_antisymm ((iInf₂_le p hp).trans ?_) ?_
      · rw [ENNReal.ofReal_add hc.le ht.1]
        exact add_le_add_right hu _
      apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := T - t))).mp
      rw [← ENNReal.ofReal_add (add_nonneg hc.le ht.1) (sub_nonneg.mpr ht.2),
        add_assoc,add_sub_cancel,he']
      exact (flux_envelope_step S P d k x (γ t)).trans (add_le_add_right hb _)
    rw [fluxRadius,heq,ENNReal.toReal_ofReal (add_nonneg hc.le ht.1)]
  refine ⟨fun t => γ (t - -T), fun t => V (t - -T), by simpa using hx,
    by simpa using hg.symm,?_,?_⟩
  · have hh : ContinuousAt (fun t : ℝ => t - -T) 0 := continuousAt_id.sub continuousAt_const
    have ht : 0 - -T ∈ Ioo (-δ) (2*d) := by
      simpa using (show T ∈ Ioo (-δ) (2*d) from ⟨(neg_lt_zero.mpr hδ).trans hT.1,hT.2⟩)
    exact (hh.eventually (isOpen_Ioo.eventually_mem ht)).mono
      fun t h => MassUnitAt.shift (hγ _ h)
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hT.1)] with t ht
  rw [hseg _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩,he,hv]
  unfold c
  ring

end RemovableSingularityLean.IntrinsicFlux
