/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPrefix
public import RemovableSingularityLean.IntrinsicFlux.FluxStrip
import RemovableSingularityLean.IntrinsicFlux.FluxLast
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import RemovableSingularityLean.IntrinsicFlux.FluxReach
import Mathlib.Tactic.Linarith

/-!
# The entire minimizing interval of a shifted fan ray

§5. For a center with the full comparison
margin, every angle has a last minimizing time. It is at least twice
the core radius and strictly below the end of the fan. Terminal ties
are included.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

theorem flux_stop {S P V K : Set E3} {p : E3} {d k δ : ℝ} {A : ℝ × ℝ → E3 × E3}
    (hs : embedded_surface S) (hPS : P ⊆ S) (hp : p ∈ P)
    (hK : IsCompact K) (hKS : K ⊆ S) (hm : ∀ x ∈ S, D S p x ≤ E d → x ∈ K)
    (hd : d ∈ Ioc (0 : ℝ) (1 / 8)) (hk : k ∈ Ioc (0 : ℝ) (1 / 128))
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hb : ∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧ fluxRadius S P d k x ≤ 5/4 * R S d x)
    (hv : Metric.closedBall p (2*d) ⊆ V) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (h0 : ∀ θ, (A (0,θ)).1 = p) :
    let l := k * R S d p / 20
    ∀ θ : ℝ, let γ := fun t => (A (t,θ)).1
    MapsTo γ (Ico 0 (2*d)) (S ∩ V) ∧ ContinuousOn γ (Ico 0 (2*d)) ∧
    ∃ T ∈ Ico (2*l) (2*d),
      (∀ t ∈ Ico 0 (2*d), fluxRadius S P d k (γ t) = l + t ↔ t ≤ T) ∧
      (∀ t ∈ Icc 0 T, D S p (γ t) = E t ∧
        fluxEnvelope S P d k (γ t) = fluxCost S d k p (γ t) ∧ l+t ≤ 5/4 * R S d (γ t)) := by
  intro l θ γ
  have hr := cappedRadius_pos hs hd.1 (hPS hp)
  have hl : 0 < l := div_pos (mul_pos hk.1 hr) (by norm_num)
  have ht : 2*l < 2*d := by
    unfold l
    linarith only [mul_le_mul_of_nonneg_right hk.2 hr.le,hr,cappedRadius_le_cap hd.1.le S p]
  obtain ⟨hmap,hc,hrc⟩ := flux_strip (P := P) (k := k) hd.1 hδ hA h0 hv
    (fun x hx y hy => flux_radius_lipschitz (hb x hx).1 (hb y hy).1) θ
  have hstart : D S p (γ (2*l)) = E (2*l) :=
    flux_reach hs (hPS hp) hK hKS hd hk hm hδ hA h0 _ (right_mem_Icc.mpr (by positivity)) θ
  have hmin := (flux_core_unique hs hPS hd.1 hk.1 hsep hp hstart.le).1
  have he : fluxRadius S P d k (γ (2*l)) = l + 2*l :=
    flux_length hd.1 hk.1 hs (hPS hp) hmin (by positivity) hstart
  have hb' (t) (h : t ∈ Ico 0 (2*d)) : fluxRadius S P d k (γ t) ≤ 5/4 * d :=
    (hb _ (hmap h)).2.trans (mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.1.le S _)
      (by norm_num))
  have hpre (T) (h : T ∈ Ico 0 (2*d)) (he : fluxRadius S P d k (γ T) = l + T) :=
    flux_prefix hs hPS hp hk.1 hδ hA h (h0 θ)
      (show fluxEnvelope S P d k (γ T) = E (l + T) by
        rw [← he,fluxRadius,ENNReal.ofReal_toReal (hb _ (hmap h)).1.ne])
  obtain ⟨T,hT,hiff⟩ := flux_last hrc hb' he hl ht
    (fun T h e t ht => (hpre T h e t ht).2.1)
  refine ⟨hmap,hc,T,hT,hiff,?_⟩
  have hT' : T ∈ Ico 0 (2*d) := ⟨(by positivity : 0 ≤ 2*l).trans hT.1,hT.2⟩
  intro t h
  obtain ⟨hdist,hshift,hcost⟩ := hpre T hT' ((hiff T hT').mpr le_rfl) t h
  exact ⟨hdist,hcost,hshift.symm.trans_le (hb _ (hmap ⟨h.1,h.2.trans_lt hT.2⟩)).2⟩

end RemovableSingularityLean.IntrinsicFlux
