/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArrival
public import RemovableSingularityLean.IntrinsicFlux.FluxRange
import RemovableSingularityLean.IntrinsicFlux.FluxFiber
import RemovableSingularityLean.IntrinsicFlux.FluxSeam
import RemovableSingularityLean.IntrinsicFlux.FluxLabel
import Mathlib.Tactic.Choose

/-!
# Finite inverse neighborhoods above one center

§5. Keep both endpoints of the angular interval for compactness,
using one common inverse at π for the two seam labels.
Every nearby ray in the compact rectangle is recovered by one of the
finitely many inverse neighborhoods above x.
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

theorem flux_profiles {S U : Set E3} {p x a b : E3} {d k δ : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (hd : 0 < d) (hne : x ≠ p) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hreg : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
        ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
          (∀ᶠ w in 𝓝 q, G (A w).1 = w) ∧ ContDiffAt ℝ 2 (fun x => (G x).1) (A q).1 ∧
          ∀ᶠ x in 𝓝[S] (A q).1, (G x).1 ∈ Ioo 0 (2*d) ∧ (A (G x)).1 = x ∧
            gapBaseGradient S (fun y => (G y).1) x = (A (G x)).2) :
    ∃ B : Set (E3 → ℝ), B.Finite ∧
      (∀ u ∈ B, ∀ v ∈ B, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) ∧
      (∀ u ∈ B, ContDiffAt ℝ 2 u x ∧ ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
      ∀ᶠ y in 𝓝 x, ∀ q ∈ (Icc (dist p x / 2) (3*d/2)) ×ˢ (Icc (-π) π),
        (A q).1 = y → ∃ u ∈ B, u y = k * R S d p / 20 + q.1 := by
  let L := (Icc (dist p x / 2) (3*d/2)) ×ˢ (Icc (-π) π)
  let X := fun q => (A q).1
  have hc : ContinuousOn X L := by
    intro q hq
    have ht := flux_range_valid (q := q) hd hne hq
    exact (hA q.1 ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩ q.2).2.fst.continuousAt.continuousWithinAt
  choose! G hg using hreg
  have hrep (q) (hq : q ∈ L) :=
    flux_seam (G := G) (q := q) hs hp ho hδ hA h0 (flux_range_valid (q := q) hd hne hq)
      (hg (fluxRep q) (flux_range_valid (q := q) hd hne hq)).2.2.1
  let N := fun q => {w | (G (fluxRep q) (X w)).1 = w.1}
  have hn (q) (hq : q ∈ L) (_ : X q = x) : N q ∈ 𝓝 q := (hrep q hq).2
  obtain ⟨C,hC,hsub,hcov⟩ := flux_fiber (isCompact_Icc.prod isCompact_Icc) hc hn
  let u := fun q y => k * R S d p / 20 + (G q y).1
  have hqC (q) (hq : q ∈ fluxRep '' C) :
      q.1 ∈ Ioo 0 (2*d) ∧ q.2 ∈ Ioc (-π) π ∧ (A q).1 = x := by
    obtain ⟨w,hw,rfl⟩ := hq
    obtain ⟨hL,hx⟩ := hsub hw
    exact ⟨flux_range_valid (q := w) hd hne hL,flux_rep_angle (q := w) hL.2,
      (congrArg Prod.fst (hrep w hL).1).trans hx⟩
  have hval (q) (hq : q ∈ fluxRep '' C) :
      u q x = k * R S d p / 20 + q.1 ∧ gapBaseGradient S (u q) x = (A q).2 := by
    obtain ⟨ht,_,hx⟩ := hqC q hq
    obtain ⟨h0',_,_,hr,he⟩ := hg q ht
    rw [hx] at h0' hr he
    have hxs : x ∈ S := hx ▸ (hA q.1 ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩ q.2).1.1
    have hvel := (he.self_of_nhdsWithin hxs).2.2
    rw [h0'] at hvel
    exact ⟨by simp only [u,h0'],
      (flux_shift_gradient hs hxs (hr.differentiableAt (by decide)) _).trans hvel⟩
  refine ⟨u '' (fluxRep '' C),(hC.image _).image _,?_,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩ _ ⟨w,hw,rfl⟩ he hv
    have ht := add_left_cancel ((hval q hq).1.symm.trans (he.trans (hval w hw).1))
    have hend := Prod.ext ((hqC q hq).2.2.trans (hqC w hw).2.2.symm)
      ((hval q hq).2.symm.trans (hv.trans (hval w hw).2))
    exact congrArg u (flux_label hs hp ho hδ hA h0 hinj (hqC q hq).2.1 (hqC w hw).2.1
      (hqC q hq).1 ht hend)
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨ht,_,hx⟩ := hqC q hq
    obtain ⟨_,_,_,hr,he⟩ := hg q ht
    rw [hx] at hr he
    refine ⟨contDiffAt_const.add hr,?_⟩
    filter_upwards [he, self_mem_nhdsWithin, nhdsWithin_le_nhds (hr.eventually (by simp))]
      with y h hy hr'
    let θ := (G q y).2
    refine ⟨δ,(G q y).1,fun t => (A (t,θ)).1,fun t => (A (t,θ)).2,
      hδ,h.1,fun t ht => (hA t ht θ).1,congrArg Prod.fst (h0 θ),h.2.1,rfl,?_⟩
    exact (flux_shift_gradient hs hy (hr'.differentiableAt (by decide)) _).trans h.2.2
  filter_upwards [hcov] with y hy
  intro w hw he
  obtain ⟨q,hq,hmem⟩ := hy w hw he
  refine ⟨u (fluxRep q),mem_image_of_mem u (mem_image_of_mem fluxRep hq),?_⟩
  change (G (fluxRep q) (X w)).1 = w.1 at hmem
  change X w = y at he
  rw [he] at hmem
  simp only [u,hmem]

end RemovableSingularityLean.IntrinsicFlux
