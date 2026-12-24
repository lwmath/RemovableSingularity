/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPrefix
public import RemovableSingularityLean.IntrinsicFlux.FluxIncoming

/-!
# Incoming velocities of the minimizing fan

§5. Translate the terminal time to zero. On every
left-hand subinterval of the minimizing ray the radius increases
at unit speed by the prefix identity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal
local notation "R" => cappedRadius

theorem flux_fan_incoming {S P : Set E3} {p : E3} {d k δ T θ : ℝ} {A : ℝ × ℝ → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hk : 0 < k) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (hT : T ∈ Ioo 0 (2 * d))
    (h0 : (A (0, θ)).1 = p)
    (he : fluxEnvelope S P d k (A (T, θ)).1 = E (k * R S d p / 20 + T)) :
    (A (T, θ)).2 ∈ fluxIncoming S (fluxRadius S P d k) (A (T, θ)).1 := by
  have hseg (s : ℝ) (hs' : s ∈ Icc 0 T) :
      fluxRadius S P d k (A (s, θ)).1 = k * R S d p / 20 + s :=
    (flux_prefix hs hPS hp hk hδ hA ⟨hT.1.le, hT.2⟩ h0 he s hs').2.1
  refine ⟨fun t => (A (t - -T, θ)).1, fun t => (A (t - -T, θ)).2, by simp, by simp, ?_, ?_⟩
  · have hc : ContinuousAt (fun t : ℝ => t - -T) 0 := continuousAt_id.sub continuousAt_const
    have ht : 0 - -T ∈ Ioo (-δ) (2 * d) := by
      simpa using (show T ∈ Ioo (-δ) (2 * d) from ⟨(neg_lt_zero.mpr hδ).trans hT.1, hT.2⟩)
    exact (hc.eventually (isOpen_Ioo.eventually_mem ht)).mono
      fun t h => MassUnitAt.shift (hA _ h θ).1
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hT.1)] with t ht
  have h : t - -T ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr ht.1.le, by rw [sub_neg_eq_add]; exact add_le_of_nonpos_left ht.2.le⟩
  rw [hseg _ h, hseg _ (right_mem_Icc.mpr hT.1.le), sub_neg_eq_add, add_comm t T, add_assoc]

end RemovableSingularityLean.IntrinsicFlux
