/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxParams
public import RemovableSingularityLean.IntrinsicFlux.FluxDouble
import RemovableSingularityLean.IntrinsicFlux.FluxFanIncoming
import RemovableSingularityLean.IntrinsicFlux.FluxTerminal

/-!
# Uniqueness of a shifted center off the interface

§5. At a common endpoint outside the interface the two
incoming velocities agree. Backward uniqueness and strict minimality
at each center then identify the initial points.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

private theorem flux_image_ray {S P : Set E3} {p : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P) (hk : 0 < k) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (h0 : ∀ θ, (A (0, θ)).1 = p)
    {u : Q} (hu : u ∈ fluxParams S P d k p A) :
    let γ := fun t => (A (t, u.2)).1
    u.1 ∈ Ico 0 (2 * d) ∧ (A u).2 ∈ fluxIncoming S (fluxRadius S P d k) (A u).1 ∧
      D S (γ 0) (A u).1 = E u.1 ∧
      ∀ t ∈ Icc 0 u.1, fluxEnvelope S P d k (γ t) = fluxCost S d k (γ 0) (γ t) := by
  intro γ
  have hl : 0 ≤ k * R S d p / 20 :=
    div_nonneg (mul_nonneg hk.le ENNReal.toReal_nonneg) (by norm_num)
  have ht : u.1 ∈ Ioo 0 (2 * d) := ⟨hl.trans_lt hu.1.1.1, hu.1.1.2⟩
  have hD := flux_params_distance hs hPS hp hk hδ hA h0 hu
  have hf : fluxEnvelope S P d k (A u).1 < ⊤ :=
    (iInf₂_le p hp).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, hD.trans_lt ENNReal.ofReal_lt_top⟩)
  have he : fluxEnvelope S P d k (A u).1 = E (k * R S d p / 20 + u.1) := by
    rw [← hu.2]
    exact (ENNReal.ofReal_toReal hf.ne).symm
  rw [show γ 0 = p from h0 u.2]
  refine ⟨Ioo_subset_Ico_self ht, flux_fan_incoming hs hPS hp hk hδ hA ht (h0 u.2) he,
    hD, fun t h => ?_⟩
  exact (flux_prefix hs hPS hp hk hδ hA (Ioo_subset_Ico_self ht) (h0 u.2) he t h).2.2

theorem flux_image_center {S P U : Set E3} {p q : E3} {d k δ ε : ℝ} {A B : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (hPS : P ⊆ S)
    (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hp' : p ∈ P) (hq' : q ∈ P) (hδ : 0 < δ) (hε : 0 < ε)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (hB : MassFlowOn S B (Ioo (-ε) (2 * d)))
    (h0 : ∀ θ, (A (0, θ)).1 = p) (h1 : ∀ θ, (B (0, θ)).1 = q) {u v : Q}
    (hu : u ∈ fluxParams S P d k p A) (hv : v ∈ fluxParams S P d k q B)
    (hx : (A u).1 = (B v).1) (hi : (A u).1 ∉ fluxInterface S (fluxRadius S P d k)) :
    p = q := by
  obtain ⟨ha, hV, he, hm⟩ := flux_image_ray hs hPS hp' hk hδ hA h0 hu
  obtain ⟨hb, hW, hf, hn⟩ := flux_image_ray hs hPS hq' hk hε hB h1 hv
  have hS : (A u).1 ∈ S := (hA u.1 ⟨(neg_lt_zero.mpr hδ).trans_le ha.1, ha.2⟩ u.2).1.1
  have hsub : (fluxIncoming S (fluxRadius S P d k) (A u).1).Subsingleton :=
    not_not.mp fun h => hi ⟨hS, h⟩
  rw [← hx] at hW
  have hp₀ : (A (0, u.2)).1 ∈ P := (h0 u.2).symm ▸ hp'
  have hq₀ : (B (0, v.2)).1 ∈ P := (h1 v.2).symm ▸ hq'
  have h := flux_terminal (γ := fun t => (A (t, u.2)).1) (V := fun t => (A (t, u.2)).2)
    (β := fun t => (B (t, v.2)).1) (W := fun t => (B (t, v.2)).2)
    hs hp ho hPS hd hk hsep hp₀ hq₀ (fun t ht => (hA t ht u.2).1)
    (fun t ht => (hB t ht v.2).1) hδ hε ha hb hm hn he hf hx (hsub hV hW)
  exact (h0 u.2).symm.trans (h.1.trans (h1 v.2))

end RemovableSingularityLean.IntrinsicFlux
