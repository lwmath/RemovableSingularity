/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLocalTime
import RemovableSingularityLean.IntrinsicFlux.FluxFanIncoming
import RemovableSingularityLean.IntrinsicFlux.FluxSingle
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import Mathlib.Tactic.Linarith

/-!
# A last minimizing time is an actual tie

§5. A unique incoming direction would provide
a polar inverse whose time represents the shifted minimum throughout
a neighborhood. That would extend minimization past the endpoint.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real
local notation "Q" => ℝ × ℝ

theorem flux_last_tie {S U P : Set E3} {p a b : E3} {d k δ t θ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ φ, A (0,φ) = (p,rayDirection a b φ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (ht : t ∈ Ioo 0 (2*d)) (hθ : θ ∈ Ioc (-π) π)
    (hPS : P ⊆ S) (hp' : p ∈ P) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hfan : ∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y →
      fluxEnvelope S P d k y < ⊤ → fluxRadius S P d k y < 2*d →
      ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A (T,φ)).1 = y ∧ D S p y = E T)
    (hreg : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
        (∀ᶠ w in 𝓝 q, G (A w).1 = w) ∧ ContDiffAt ℝ 2 (fun y => (G y).1) (A q).1 ∧
        ∀ᶠ y in 𝓝[S] (A q).1, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y ∧
          gapBaseGradient S (fun z => (G z).1) y = (A (G y)).2)
    (hstop : ∀ r ∈ Ico 0 (2*d), fluxRadius S P d k (A (r,θ)).1 = k * R S d p / 20 + r ↔ r ≤ t)
    (hD : D S p (A (t,θ)).1 = E t)
    (hact : fluxEnvelope S P d k (A (t,θ)).1 = fluxCost S d k p (A (t,θ)).1)
    (hbound : k * R S d p / 20 + t ≤ 5/4 * R S d (A (t,θ)).1)
    (hmin : let x := (A (t,θ)).1
      x ∉ P → ∃ C : Set (E3 → ℝ), C.Finite ∧
        (∀ u ∈ C, ∀ w ∈ C, u x = w x → gapBaseGradient S u x = gapBaseGradient S w x → u = w) ∧
        (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
        ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
          ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧ fluxRadius S P d k y ≤ u y) :
    (A (t,θ)).1 ∈ fluxInterface S (fluxRadius S P d k) := by
  let x := (A (t,θ)).1
  let s := fluxRadius S P d k
  have hd : 0 < d := by linarith only [ht.1,ht.2]
  have hi : t ∈ Ioo (-δ) (2*d) := ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩
  have hx := (hA t hi θ).1.1
  have hne : x ≠ p := by
    intro he
    change D S p x = E t at hD
    rw [he,intrinsicEDist_self (hPS hp')] at hD
    exact (ENNReal.ofReal_pos.mpr ht.1).ne hD
  have hn : x ∉ P := by
    intro h
    obtain ⟨hc,hu⟩ := flux_core_unique hs hPS hd hk hsep h
      ((intrinsicEDist_self hx).trans_le bot_le)
    exact (hu p hp' hne.symm).ne (hc.symm.trans hact)
  obtain ⟨C,hC,hu,ha,hm⟩ := hmin hn
  by_contra hoff
  obtain ⟨u,huc,hl⟩ := flux_single hx hC hu hm (flux_active hs hd hk hPS hC ha hm) hoff
  have he := (hstop t ⟨ht.1.le,ht.2⟩).mpr le_rfl
  have hb : s x ≤ 5/4*d := he.trans_le (hbound.trans
    (mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.le S x) (by norm_num)))
  have hE : fluxEnvelope S P d k x = E (k * R S d p / 20 + t) := by
    have hr := cappedRadius_pos hs hd (hPS hp')
    rw [hact,fluxCost,hD,ENNReal.ofReal_add (by positivity) ht.1.le]
  have hv := flux_fan_incoming hs hPS hp' hk hδ hA ht (congrArg Prod.fst (h0 θ)) hE
  have h := hl.self_of_nhdsWithin hx
  rw [h.2.2.2.1,mem_singleton_iff] at hv
  obtain ⟨G,_,_,hleft,_,hy⟩ := flux_local_time hs hp ho hδ hA h0 hinj ht hθ hPS hp' hk hsep
    hfan hreg hne hb h.1 (h.2.1.symm.trans he) hv.symm (ha u huc)
    (hl.mono fun _ hy => ⟨hy.2.1,hy.2.2.2.1⟩)
  have hc : ContinuousAt (fun r => (r,θ)) t := continuousAt_id.prodMk_nhds continuousAt_const
  have hu' := hA.position hi θ
  have hf : Tendsto (fun r => (A (r,θ)).1) (𝓝 t) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu'.2.1.continuousAt,hu'.2.2.1⟩
  have hb' : ∀ᶠ r in 𝓝 t, r ≤ t := by
    filter_upwards [hc.eventually hleft,hf.eventually hy,isOpen_Ioo.eventually_mem ht]
      with r hr hval ht'
    exact (hstop r ⟨ht'.1.le,ht'.2⟩).mp (by rw [hval.1,hr])
  obtain ⟨r,hr,hlt⟩ := ((hb'.filter_mono (nhdsWithin_le_nhds (s := Ioi t))).and
    self_mem_nhdsWithin).exists
  exact (not_lt.mpr hr) hlt

end RemovableSingularityLean.IntrinsicFlux
