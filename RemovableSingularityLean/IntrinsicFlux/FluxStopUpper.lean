/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCenters
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
public import Mathlib.Topology.Semicontinuity.Defs
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.NormNum

/-!
# Upper semicontinuity of the last minimizing time

§5. For a fixed time past the last minimum,
the shifted radius differs from the shifted time. This inequality
persists for nearby angles by continuity on the fan.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped ENNReal Real

local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_stop_upper_on {I : Set ℝ} {S P : Set E3} {p : E3} {d k δ : ℝ}
    {A : ℝ × ℝ → E3 × E3} {T : ℝ → ℝ}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (h0 : ∀ θ, (A (0, θ)).1 = p) :
    let l := k * R S d p / 20
    (∀ θ ∈ I, T θ ∈ Ico (2 * l) (2 * d) ∧
      ∀ t ∈ Ico 0 (2 * d), fluxRadius S P d k (A (t, θ)).1 = l + t ↔ t ≤ T θ) →
    UpperSemicontinuousOn T I := by
  intro l hstop θ hθ t ht
  rcases le_or_gt (2 * d) t with hb | hb
  · filter_upwards [self_mem_nhdsWithin] with φ hφ
    exact (hstop φ hφ).1.2.trans_le hb
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp))) (by norm_num)
  have ht0 := ((mul_pos zero_lt_two hl).trans_le (hstop θ hθ).1.1).trans ht
  have hi : t ∈ Ioo (-δ) (2 * d) := ⟨(neg_lt_zero.mpr hδ).trans ht0, hb⟩
  let X := fun φ => (A (t, φ)).1
  have hfin (φ) : fluxEnvelope S P d k (X φ) < ⊤ := by
    have hu := mass_unit_distance (γ := fun u => (A (u, φ)).1) (V := fun u => (A (u, φ)).2)
      ht0.le (fun u h => (hA u ⟨(neg_lt_zero.mpr hδ).trans_le h.1, h.2.trans_lt hb⟩ φ).1)
    rw [h0] at hu
    exact (iInf₂_le p hp).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, hu.trans_lt ENNReal.ofReal_lt_top⟩)
  have hm : MapsTo X I S := fun φ _ => (hA t hi φ).1.1
  have hc : ContinuousOn X I := by
    intro φ _
    have hpair : ContinuousAt (fun ψ => (t, ψ)) φ := continuousAt_const.prodMk continuousAt_id
    exact ((hA t hi φ).2.continuousAt.fst.comp hpair).continuousWithinAt
  have hr : ContinuousWithinAt (fun φ => fluxRadius S P d k (X φ)) I θ := by
    have hdist := (mass_distance_continuous hs (X θ)).comp hc hm θ hθ
    refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
    have he : D S (X θ) (X θ) < ε := (intrinsicEDist_self (hm hθ)).trans_lt hε
    filter_upwards [hdist.eventually (gt_mem_nhds he)] with φ hlt
    rw [edist_comm]
    exact (flux_radius_lipschitz (hfin θ) (hfin φ)).trans_lt hlt
  have hne : fluxRadius S P d k (X θ) ≠ l + t :=
    fun h => ht.not_ge (((hstop θ hθ).2 t ⟨ht0.le, hb⟩).mp h)
  filter_upwards [self_mem_nhdsWithin, hr.tendsto.eventually_ne hne] with φ hφ h
  exact lt_of_not_ge fun hle => h (((hstop φ hφ).2 t ⟨ht0.le, hb⟩).mpr hle)

theorem flux_stop_upper {S P : Set E3} {p : E3} {d k δ : ℝ} {A : ℝ × ℝ → E3 × E3} {T : ℝ → ℝ}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hd : 0 < d) (hk : 0 < k)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (h0 : ∀ θ, (A (0, θ)).1 = p) :
    let l := k * R S d p / 20
    (∀ θ ∈ Ioc (-π) π, T θ ∈ Ico (2 * l) (2 * d) ∧
      ∀ t ∈ Ico 0 (2 * d), fluxRadius S P d k (A (t, θ)).1 = l + t ↔ t ≤ T θ) →
    UpperSemicontinuousOn T (Ioc (-π) π) :=
  flux_stop_upper_on (T := T) (I := Ioc (-π) π) hs hPS hp hd hk hδ hA h0

end RemovableSingularityLean.IntrinsicFlux
