/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDivergence
public import RemovableSingularityLean.IntrinsicFlux.FluxLocalTime
public import RemovableSingularityLean.IntrinsicFlux.FluxMargin
import RemovableSingularityLean.IntrinsicFlux.FluxCore
import Mathlib.Tactic.Linarith

/-!
# Divergence on the strict interior of the minimizing ray

§5. The minimizing segment supplies a
two-sided contact at each interior time. Recover its local inverse
and compute the divergence of the intrinsic direction itself.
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

theorem flux_cell_div {S U P : Set E3} {p a b : E3} {d k δ T θ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ φ, A (0,φ) = (p,rayDirection a b φ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hT : T < 2*d) (hθ : θ ∈ Ioc (-π) π)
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
    {j m : ℝ → ℝ}
    (hjac : ∀ r ∈ Ico 0 (2*d),
      let L := fderiv ℝ (fun y => (A y).1) (r,θ)
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
      ⟪L (0,1), L (0,1)⟫ = j r ^ 2 ∧ HasDerivAt j (m r) r ∧ r/2 ≤ j r)
    (hseg : ∀ r ∈ Icc 0 T, let y := (A (r,θ)).1
      D S p y = E r ∧ fluxEnvelope S P d k y = fluxCost S d k p y ∧
        k * R S d p / 20 + r ≤ 5/4 * R S d y)
    (hmin : ∀ r ∈ Ioo 0 T, let x := (A (r,θ)).1
      x ∉ P → ∃ C : Set (E3 → ℝ), C.Finite ∧
        (∀ u ∈ C, ∀ w ∈ C, u x = w x → gapBaseGradient S u x = gapBaseGradient S w x → u = w) ∧
        (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
        ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
          ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧ fluxRadius S P d k y ≤ u y) :
    let s := fluxRadius S P d k
    ∀ t ∈ Ioo 0 T, let x := (A (t,θ)).1
      x ∉ P ∧ x ∉ fluxInterface S s ∧ fluxIncoming S s x = {(A (t,θ)).2} ∧
        (∃ u : E3 → ℝ, ContDiffAt ℝ 2 u x ∧ ∀ᶠ y in 𝓝[S] x,
          s y = u y ∧ fluxDirection S s y = gapBaseGradient S u y) ∧
        fluxHasDiv S (fluxDirection S s) x (m t / j t) := by
  intro s t ht x
  let γ := fun r => (A (r,θ)).1
  let l := k * R S d p / 20
  have hd : 0 < d := by linarith only [ht.1,ht.2,hT]
  have hi : Ioo (0 : ℝ) T ⊆ Ioo (-δ) (2*d) :=
    fun _ h => ⟨(neg_lt_zero.mpr hδ).trans h.1,h.2.trans hT⟩
  have hh (r) (h : r ∈ Ioo 0 T) : s (γ r) = l + r :=
    flux_length hd hk hs (hPS hp') (hseg r (Ioo_subset_Icc_self h)).2.1
      h.1.le (hseg r (Ioo_subset_Icc_self h)).1
  obtain ⟨hD,hact,hbound⟩ := hseg t (Ioo_subset_Icc_self ht)
  have hx := (hA t (hi ht) θ).1.1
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
  obtain ⟨C,hC,hu,ha,hm⟩ := hmin t ht hn
  have hline : ∀ᶠ r in 𝓝 t, γ r ∈ S ∧ s (γ r) = s x + (r-t) := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with r h
    refine ⟨(hA r (hi h) θ).1.1,?_⟩
    rw [hh r h,show s x = l+t from hh t ht]
    ring
  obtain ⟨hoff,hinc,u,huc,hcu,hgu,hl⟩ := flux_unique hs hd hk hPS rfl
    (hA t (hi ht) θ).1.2.2.1 (hA t (hi ht) θ).1.2.1 hline hC hu ha hm
  have hb : s x ≤ 5/4*d := (hh t ht).trans_le (hbound.trans
    (mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.le S x) (by norm_num)))
  have ht' : t ∈ Ioo 0 (2*d) := ⟨ht.1,ht.2.trans hT⟩
  obtain ⟨G,hg,hc,hi',_,hy⟩ := flux_local_time hs hp ho hδ hA h0 hinj ht' hθ
    hPS hp' hk hsep hfan hreg hne hb hcu ((hl.self_of_nhdsWithin hx).1.symm.trans (hh t ht))
      hgu (ha u huc) hl
  refine ⟨hn,hoff,hinc,⟨u,hcu,?_⟩,flux_divergence hs hp ho hδ hA ht' hc hg hi' hjac ?_⟩
  · exact hl.mono fun _ h => ⟨h.1,flux_direction_eq h.2⟩
  exact hy.mono fun _ h => h.2.1.symm

end RemovableSingularityLean.IntrinsicFlux
