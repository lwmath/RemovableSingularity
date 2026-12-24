/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRecover
public import RemovableSingularityLean.IntrinsicFlux.FluxUnique
import RemovableSingularityLean.IntrinsicFlux.FluxNearCenter
import RemovableSingularityLean.IntrinsicFlux.FluxFanIncoming
import Mathlib.Tactic.Linarith

/-!
# Identifying the polar inverse with the active cell

§5. The local active branch stays with
the same center. Its nearby minimizing rays are in the same fan.
The recovered time and terminal velocity therefore realize the
intrinsic radius and direction on a surface neighborhood.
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

theorem flux_local_time {S U P : Set E3} {p a b : E3} {d k δ t θ : ℝ} {A : Q → E3 × E3}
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
    {u : E3 → ℝ}
    (hne : (A (t,θ)).1 ≠ p)
    (hb : fluxRadius S P d k (A (t,θ)).1 ≤ 5/4*d)
    (hu : ContDiffAt ℝ 2 u (A (t,θ)).1)
    (he : u (A (t,θ)).1 = k * R S d p / 20 + t)
    (hg : gapBaseGradient S u (A (t,θ)).1 = (A (t,θ)).2)
    (ha : ∃ q ∈ P, ∀ᶠ y in 𝓝[S] (A (t,θ)).1, fluxArrival S d k q u y)
    (hl : ∀ᶠ y in 𝓝[S] (A (t,θ)).1, fluxRadius S P d k y = u y ∧
      fluxIncoming S (fluxRadius S P d k) y = {gapBaseGradient S u y}) :
    let x := (A (t,θ)).1
    ∃ G : E3 → Q, G x = (t,θ) ∧ ContDiffAt ℝ 1 G x ∧
      (∀ᶠ w in 𝓝 (t,θ), G (A w).1 = w) ∧ ContDiffAt ℝ 2 (fun y => (G y).1) x ∧
      ∀ᶠ y in 𝓝[S] x, fluxRadius S P d k y = k * R S d p / 20 + (G y).1 ∧
        fluxDirection S (fluxRadius S P d k) y = (A (G y)).2 ∧
        gapBaseGradient S (fun z => (G z).1) y = (A (G y)).2 := by
  intro x
  let l := k * R S d p / 20
  have hd : 0 < d := by linarith only [ht.1,ht.2]
  have hpos : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp'))) (by norm_num)
  have hx : x ∈ S := (hA t ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩ θ).1.1
  have harr : fluxArrival S d k p u x :=
    ⟨δ,t,fun r => (A (r,θ)).1,fun r => (A (r,θ)).2,hδ,ht,
      fun r hr => (hA r hr θ).1,congrArg Prod.fst (h0 θ),rfl,he,hg⟩
  have hnear := flux_near_center hs hp ho hPS hd hk hsep hp' hx harr ha rfl rfl
    (hl.mono fun _ h => h.1)
  have hx' := hl.self_of_nhdsWithin hx
  have hvel (φ) (hφ : (A (t,φ)).1 = x) : (A (t,φ)).2 = (A (t,θ)).2 := by
    have hh : fluxEnvelope S P d k (A (t,φ)).1 = E (l + t) := by
      rw [hφ,← show u x = l + t from he,← hx'.1,fluxRadius,
        ENNReal.ofReal_toReal (hnear.self_of_nhdsWithin hx).2.ne]
    have hi := flux_fan_incoming hs hPS hp' hk hδ hA ht (congrArg Prod.fst (h0 φ)) hh
    rw [hφ,hx'.2,mem_singleton_iff] at hi
    exact hi.trans hg
  obtain ⟨G,hg₀,hc,hi,hr,hy,hcov⟩ :=
    flux_recover hs hp ho hδ hA h0 hinj ht hθ hu.continuousAt he hvel hreg
  refine ⟨G,hg₀,hc,hi,hr,?_⟩
  have hu' : u x < 3*d/2 := by rw [← hx'.1]; linarith only [hd,hb]
  filter_upwards [hnear,hl,hy,nhdsWithin_le_nhds hcov,
    nhdsWithin_le_nhds (hu.continuousAt.eventually (gt_mem_nhds hu')),
    nhdsWithin_le_nhds (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem hne)]
    with y hm hl' hy' hc' hb' hne'
  obtain ⟨T,hT,φ,hφ,hA',hD⟩ := hfan y hne' hm.1 hm.2
    (hl'.1.trans_lt (lt_trans hb' (by linarith only [hd])))
  have hs' := flux_length hd hk hs (hPS hp') hm.1 hT.1.le hD
  have ht' : T ≤ 3*d/2 := by
    have h : u y = l + T := hl'.1.symm.trans hs'
    linarith only [h,hpos,show u y < 3*d/2 from hb']
  have htG := hc' (T,φ) ⟨⟨hT.1.le,ht'⟩,hφ.1.le,hφ.2⟩ hA' (hl'.1.symm.trans hs')
  have hshift : fluxRadius S P d k y = l + (G y).1 := by rw [htG]; exact hs'
  refine ⟨hshift,?_,hy'.2.2⟩
  have hE : fluxEnvelope S P d k (A (G y)).1 = E (l + (G y).1) := by
    rw [hy'.2.1,← hshift,fluxRadius,ENNReal.ofReal_toReal hm.2.ne]
  have hm' := flux_fan_incoming hs hPS hp' hk hδ hA hy'.1
    (congrArg Prod.fst (h0 (G y).2)) hE
  change (A (G y)).2 ∈ fluxIncoming S (fluxRadius S P d k) (A (G y)).1 at hm'
  rw [hy'.2.1,hl'.2,mem_singleton_iff] at hm'
  exact (flux_direction_eq hl'.2).trans hm'.symm

end RemovableSingularityLean.IntrinsicFlux
