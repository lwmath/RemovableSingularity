/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPrefix
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Topology.Order.IsLocallyClosed

/-!
# Shifted minimizing parameters outside the core

§5. The envelope is finite throughout the fan because the
center is reachable along each ray. Its real value is therefore continuous
in both parameters, and equality with the shifted time is relatively closed.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped ENNReal Real

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius
local notation "Q" => ℝ × ℝ

/-- Parameters past the core radius at which the ray still realizes the shifted minimum. -/
@[expose] def fluxParams (S P : Set E3) (d k : ℝ) (p : E3) (A : Q → E3 × E3) : Set Q :=
  {q ∈ Ioo (k * R S d p / 20) (2 * d) ×ˢ Ioc (-π) π |
    fluxRadius S P d k (A q).1 = k * R S d p / 20 + q.1}

variable {S P : Set E3} {p : E3} {d k δ : ℝ} {A : Q → E3 × E3}

private theorem flux_param_finite (hp : p ∈ P) (hk : 0 < k) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (h0 : ∀ θ, (A (0, θ)).1 = p)
    {q : Q} (ht : q.1 ∈ Ioo (k * R S d p / 20) (2 * d)) :
    q.1 ∈ Ico 0 (2 * d) ∧ fluxEnvelope S P d k (A q).1 < ⊤ := by
  have hl : 0 ≤ k * R S d p / 20 :=
    div_nonneg (mul_nonneg hk.le ENNReal.toReal_nonneg) (by norm_num)
  have ht0 := hl.trans ht.1.le
  have h := mass_unit_distance (γ := fun t => (A (t, q.2)).1) (V := fun t => (A (t, q.2)).2)
    ht0 (fun t hu => (hA t ⟨(neg_lt_zero.mpr hδ).trans_le hu.1, hu.2.trans_lt ht.2⟩ q.2).1)
  rw [h0] at h
  refine ⟨⟨ht0, ht.2⟩, (iInf₂_le p hp).trans_lt ?_⟩
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, h.trans_lt ENNReal.ofReal_lt_top⟩

theorem flux_params_sigma (hs : embedded_surface S) (hp : p ∈ P) (hk : 0 < k)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2 * d)))
    (h0 : ∀ θ, (A (0, θ)).1 = p) :
    IsSigmaCompact (fluxParams S P d k p A) := by
  let l := k * R S d p / 20
  let J := Ioo l (2 * d) ×ˢ Ioc (-π) π
  let X := fun q : Q => (A q).1
  have hfin (q : Q) (hq : q ∈ J) := flux_param_finite hp hk hδ hA h0 (q := q) hq.1
  have htime (q : Q) (hq : q ∈ J) : q.1 ∈ Ioo (-δ) (2 * d) :=
    ⟨(neg_lt_zero.mpr hδ).trans_le (hfin q hq).1.1, hq.1.2⟩
  have hm : MapsTo X J S := fun q hq => (hA _ (htime q hq) q.2).1.1
  have hc : ContinuousOn X J := fun q hq =>
    (hA _ (htime q hq) q.2).2.continuousAt.fst.continuousWithinAt
  have hr : ContinuousOn (fun q => fluxRadius S P d k (X q)) J := by
    intro q hq
    have hd := (mass_distance_continuous hs (X q)).comp hc hm q hq
    refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
    have he : D S (X q) (X q) < ε := (intrinsicEDist_self (hm hq)).trans_lt hε
    filter_upwards [self_mem_nhdsWithin, hd.eventually (gt_mem_nhds he)] with r hJ hlt
    rw [edist_comm]
    exact (flux_radius_lipschitz (hfin q hq).2 (hfin r hJ).2).trans_lt hlt
  have hJ : IsLocallyClosed J :=
    (isLocallyClosed_Ioo.preimage continuous_fst).inter
      (isLocallyClosed_Ioc.preimage continuous_snd)
  have hf : ContinuousOn (fun q => (fluxRadius S P d k (X q), l + q.1)) J :=
    hr.prodMk (continuous_const.add continuous_fst).continuousOn
  obtain ⟨U, hU, he⟩ := continuousOn_iff_isClosed.mp hf (diagonal ℝ) isClosed_diagonal
  have hclosed : IsLocallyClosed (fluxParams S P d k p A) := by
    have h := hU.isLocallyClosed.inter hJ
    rw [← he, inter_comm] at h
    exact h
  let : LocallyCompactSpace (fluxParams S P d k p A) := hclosed.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

theorem flux_params_distance (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P)
    (hk : 0 < k) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2 * d)))
    (h0 : ∀ θ, (A (0, θ)).1 = p) {q : Q} (hq : q ∈ fluxParams S P d k p A) :
    D S p (A q).1 = E q.1 := by
  obtain ⟨ht, hf⟩ := flux_param_finite hp hk hδ hA h0 (q := q) hq.1.1
  have he : fluxEnvelope S P d k (A q).1 = E (k * R S d p / 20 + q.1) := by
    rw [← hq.2]
    exact (ENNReal.ofReal_toReal hf.ne).symm
  exact (flux_prefix hs hPS hp hk hδ hA ht (h0 q.2) he q.1 (right_mem_Icc.mpr ht.1)).1

end RemovableSingularityLean.IntrinsicFlux
