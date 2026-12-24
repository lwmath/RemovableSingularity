/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.IntrinsicFlux.FluxStrip
import RemovableSingularityLean.IntrinsicFlux.FluxMargin
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import RemovableSingularityLean.IntrinsicFlux.FluxPrefix
import RemovableSingularityLean.IntrinsicFlux.FluxUnique
import Mathlib.Tactic.Ring

/-!
# A single radius branch near a strict ray point

§5. Before the stop, the shifted length
identifies the unique active branch. Its gradient agrees with the
incoming velocity throughout a time interval about the given point.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature
open scoped Real

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal

theorem flux_ray_branch {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {θ t : ℝ} (hθ : θ ∈ Ioc (-π) π) (ht : t ∈ Ioo 0 (T p θ)) :
    let l := k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    let x := (A p (t,θ)).1
    x ∈ S ∩ V ∧ x ∉ P ∧ s x = l+t ∧
      ∃ u : E3 → ℝ, ContDiffAt ℝ 2 u x ∧ gapBaseGradient S u x = (A p (t,θ)).2 ∧
        (∀ᶠ y in 𝓝[S] x, s y = u y ∧ fluxDirection S s y = gapBaseGradient S u y ∧
          ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1) ∧
        ∀ᶠ r in 𝓝 t, gapBaseGradient S u (A p (r,θ)).1 = (A p (r,θ)).2 := by
  intro l s x
  let γ := fun r => (A p (r,θ)).1
  have hPK := hsel.2.1
  have hsep := hsel.2.2.2.1
  have hbnd := hsel.2.2.2.2.2.2.1
  have hlip := hsel.2.2.2.2.2.2.2.1
  have hmin := hsel.2.2.2.2.2.2.2.2.1
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨a,b,δ,hδ,_,_,_,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp
  obtain ⟨hT,hrad,_,hinc,_⟩ := hstop θ hθ
  have hPS : P ⊆ S := hPK.trans inter_subset_left
  obtain ⟨w,hw,hmarg,hw'⟩ := hp.2
  have hV := flux_margin hd hw hmarg (fun z hz => ⟨(hbnd z hz).1,(hbnd z hz).2.2.1⟩) hw'
  have hmap := (flux_strip (p := p) (P := P) (k := k) hd hδ hA (fun φ => congrArg Prod.fst (h0 φ)) hV hlip θ).1
  have hi : t ∈ Ico 0 (2*d) := ⟨ht.1.le,ht.2.trans hT.2⟩
  have hx : x ∈ S ∩ V := hmap hi
  have hsx : s x = l+t := (hrad t hi).mpr ht.2.le
  have he : fluxEnvelope S P d k x = E (l+t) := by
    rw [← hsx]
    exact (ENNReal.ofReal_toReal (hbnd x hx).1.ne).symm
  obtain ⟨hD,_,hact⟩ := flux_prefix (θ := θ) hs hPS hp.1 hk hδ hA hi
    (congrArg Prod.fst (h0 θ)) he t (right_mem_Icc.mpr ht.1.le)
  have hn : x ∉ P := by
    intro h
    have hne : x ≠ p := by
      intro hh
      change intrinsicEDist S p x = E t at hD
      rw [hh,intrinsicEDist_self (hPS hp.1)] at hD
      exact (ENNReal.ofReal_pos.mpr ht.1).ne hD
    obtain ⟨hc,hu⟩ := flux_core_unique hs hPS hd hk hsep h
      ((intrinsicEDist_self hx.1).trans_le bot_le)
    exact (hu p hp.1 hne.symm).ne (hc.symm.trans hact)
  obtain ⟨C,hC,_,hu,ha,hm⟩ := hmin x hx hn
  have hline : ∀ᶠ r in 𝓝 t, γ r ∈ S ∧ s (γ r) = s x + (r-t) := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with r hr
    have hr' : r ∈ Ico 0 (2*d) := ⟨hr.1.le,hr.2.trans hT.2⟩
    refine ⟨(hmap hr').1,?_⟩
    rw [show s (γ r) = l + r from (hrad r hr').mpr hr.2.le,hsx]
    ring
  have hv := (hA t ⟨(neg_lt_zero.mpr hδ).trans ht.1,hi.2⟩ θ).1
  obtain ⟨_,_,u,huc,hcu,hgu,hl⟩ := flux_unique (γ := γ) (t := t) hs hd hk hPS rfl
    hv.2.2.1 hv.2.1 hline hC hu ha hm
  refine ⟨hx,hn,hsx,u,hcu,hgu,?_,?_⟩
  · filter_upwards [hl,hm] with y hy hy'
    exact ⟨hy.1,flux_direction_eq hy.2,(hy'.2 u huc).1,(hy'.2 u huc).2.1⟩
  have htend : Tendsto γ (𝓝 t) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv.2.2.1.continuousAt,hline.mono fun _ h => h.1⟩
  filter_upwards [htend.eventually hl,isOpen_Ioo.eventually_mem ht] with r hr hr'
  exact (flux_direction_eq hr.2).symm.trans (flux_direction_eq (hinc r hr').2)

end RemovableSingularityLean.IntrinsicFlux
