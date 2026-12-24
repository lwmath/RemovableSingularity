/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
public import RemovableSingularityLean.IntrinsicFlux.FluxStopSeam
import RemovableSingularityLean.IntrinsicFlux.FluxStopUpper
import RemovableSingularityLean.IntrinsicFlux.FluxStopContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxStopLift
import RemovableSingularityLean.IntrinsicFlux.FluxStrip
import RemovableSingularityLean.IntrinsicFlux.FluxMargin
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import RemovableSingularityLean.IntrinsicFlux.FluxPrefix
import RemovableSingularityLean.IntrinsicFlux.FluxUnique
import Mathlib.Tactic.Ring

/-!
# Continuity of the actual stopping times

§5. The local upper supports stay on a single branch
in a neighborhood of each strict minimizing point. Compactness
then excludes earlier stops along nearby rays.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

private theorem flux_turn_free {S V P : Set E3} {p : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    {T : ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hPS : P ⊆ S) (hp : p ∈ P)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hbnd : ∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤)
    (hmin : ∀ x ∈ S ∩ V, x ∉ P →
      ∃ C : Set (E3 → ℝ), C.Finite ∧ C.Nonempty ∧
        (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) ∧
        (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
        ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
          ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧
            fluxRadius S P d k y ≤ u y)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) {θ t : ℝ}
    (h0 : (A (0,θ)).1 = p)
    (hmap : MapsTo (fun r => (A (r,θ)).1) (Ico 0 (2*d)) (S ∩ V))
    (hT : T θ < 2*d) (heq : ∀ t ∈ Ico 0 (2*d),
      fluxRadius S P d k (A (t,θ)).1 = k * R S d p / 20 + t ↔ t ≤ T θ)
    (ht : t ∈ Ioo 0 (T θ)) :
    ∀ᶠ y in 𝓝[S] (A (t,θ)).1, y ∉ fluxInterface S (fluxRadius S P d k) := by
  let l := k * R S d p / 20
  let γ := fun r => (A (r,θ)).1
  let s := fluxRadius S P d k
  have hi : t ∈ Ico 0 (2*d) := ⟨ht.1.le,ht.2.trans hT⟩
  have hx : γ t ∈ S ∩ V := hmap hi
  have he : fluxEnvelope S P d k (γ t) = E (l + t) := by
    rw [← show fluxRadius S P d k (γ t) = l + t from (heq t hi).mpr ht.2.le]
    exact (ENNReal.ofReal_toReal (hbnd _ hx).ne).symm
  obtain ⟨hD,hsx,hact⟩ := flux_prefix (θ := θ) hs hPS hp hk hδ hA hi
    h0 he t (right_mem_Icc.mpr ht.1.le)
  have hn : γ t ∉ P := by
    intro h
    have hne : γ t ≠ p := by
      intro hh
      change D S p (γ t) = E t at hD
      rw [hh,intrinsicEDist_self (hPS hp)] at hD
      exact (ENNReal.ofReal_pos.mpr ht.1).ne hD
    obtain ⟨hc,hu⟩ := flux_core_unique hs hPS hd hk hsep h
      ((intrinsicEDist_self hx.1).trans_le bot_le)
    exact (hu p hp hne.symm).ne (hc.symm.trans hact)
  obtain ⟨C,hC,_,hu,ha,hm⟩ := hmin _ hx hn
  have hline : ∀ᶠ r in 𝓝 t, γ r ∈ S ∧ s (γ r) = s (γ t) + (r-t) := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with r hr
    have hr' : r ∈ Ico 0 (2*d) := ⟨hr.1.le,hr.2.trans hT⟩
    refine ⟨(hmap hr').1,?_⟩
    rw [show s (γ r) = l + r from (heq r hr').mpr hr.2.le,show s (γ t) = l+t from hsx]
    ring
  have hv := (hA t ⟨(neg_lt_zero.mpr hδ).trans ht.1,hi.2⟩ θ).1
  obtain ⟨_,_,u,_,_,_,hh⟩ := flux_unique (γ := γ) (t := t) hs hd hk hPS rfl hv.2.2.1 hv.2.1 hline hC hu ha hm
  filter_upwards [hh] with y hy h
  apply h.2
  rw [hy.2]
  exact subsingleton_singleton

theorem flux_turn_continuous {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k) :
    let τ := fluxClosedStop (T p)
    let y := fun θ => (A p (τ θ,θ)).1
    let s := fluxRadius S P d k
    let l := k * R S d p / 20
    MassFlowOn S (A p) (Ioo 0 (2*d)) ∧
    (∀ t ∈ Ioo 0 (2*d), Function.Periodic (fun θ => A p (t,θ)) (2*π)) ∧
    ContinuousOn τ (Icc (-π) π) ∧
    ∀ θ ∈ Icc (-π) π, τ θ ∈ Ico (2*l) (2*d) ∧ τ θ ∈ Ioo 0 (2*d) ∧
      s (y θ) = l + τ θ ∧ y θ ∈ fluxInterface S s ∩ V ∧
      ∃ g : E3 → ℝ, g (y θ) = θ ∧ ∀ᶠ φ in 𝓝[Icc (-π) π] θ, g (y φ) = φ := by
  intro τ y s l
  obtain ⟨_,hPK,_,hsep,_,_,hbnd,hlip,hmin,_,_,_,_,⟨G,hG,_⟩,_,hfan,_⟩ := hsel
  obtain ⟨⟨a,b,δ,hδ,_,_,_,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp.1))) (by norm_num)
  obtain ⟨w,hw,hmarg,hw'⟩ := hp.2
  have hV := flux_margin hd hw hmarg (fun z hz => ⟨(hbnd z hz).1,(hbnd z hz).2.2.1⟩) hw'
  have hmap (θ) := (flux_strip (p := p) (P := P) (k := k) hd hδ hA
    (fun φ => congrArg Prod.fst (h0 φ)) hV hlip θ).1
  obtain ⟨hper,hc⟩ := flux_stop_seam (T := T p) (s := s) hs hproper ho hd hδ hl hA h0
    (fun θ hθ => ⟨(hstop θ hθ).1,(hstop θ hθ).2.1,(hstop θ hθ).2.2.1⟩)
  have he (t) (ht : t ∈ Ioo 0 (2*d)) : t ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩
  have hu : UpperSemicontinuousOn τ (Icc (-π) π) :=
    flux_stop_upper_on (T := τ) hs hPS hp.1 hd hk hδ hA (fun θ => congrArg Prod.fst (h0 θ))
      (fun θ hθ => ⟨(hc θ hθ).1,(hc θ hθ).2.1⟩)
  have hcont : ContinuousOn τ (Icc (-π) π) := by
    refine flux_stop_continuous (s := s) hδ hl hA hu (fun θ hθ =>
      ⟨(hc θ hθ).1,(hc θ hθ).2.2.1⟩) ?_
    intro θ hθ t ht
    exact flux_turn_free (θ := θ) (T := τ) hs hd hk hPS hp.1 hsep (fun z hz => (hbnd z hz).1)
      hmin hδ hA (congrArg Prod.fst (h0 θ)) (hmap θ) (hc θ hθ).1.2 (hc θ hθ).2.1 ht
  refine ⟨fun t ht => hA t (he t ht),fun t ht => hper t (he t ht),hcont,?_⟩
  intro θ hθ
  obtain ⟨ht,hstop',hi,φ,hφ,hτ,hshift⟩ := hc θ hθ
  have ht' : τ θ ∈ Ioo 0 (2*d) := ⟨(mul_pos zero_lt_two hl).trans_le ht.1,ht.2⟩
  have ht₀ := Ioo_subset_Ico_self ht'
  refine ⟨ht,ht',(hstop' _ ht₀).mpr le_rfl,⟨hi,(hmap θ ht₀).2⟩,?_⟩
  have hchart : FluxAngleChart S s (A p) (τ θ,φ) (G (p,φ)) := by
    rw [show τ θ = T p φ from hτ]
    exact hG (p,φ) ⟨hp,hφ⟩
  exact flux_stop_lift (hcont θ hθ) ht' (fun t h => hshift t (he t h)) hchart

end RemovableSingularityLean.IntrinsicFlux
