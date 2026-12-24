/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxImmersion
public import RemovableSingularityLean.IntrinsicFlux.FluxGradient
public import RemovableSingularityLean.IntrinsicFlux.FluxInvert
import RemovableSingularityLean.IntrinsicFlux.FluxTime

/-!
# A smooth local distance branch in the polar fan

§5. Invert the projected polar map, then differentiate the
ambient retraction. The scalar time is C² and its tangential gradient
on the entire local patch is the terminal velocity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

theorem flux_branch {S U : Set E3} {F : Q → E3 × E3} {δ d : ℝ} {p : Q}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hF : MassFlowOn S F (Ioo (-δ) (2*d)))
    (hreg : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let L := fderiv ℝ (fun y => (F y).1) q
      Function.Injective L ∧ ∀ w, ⟪(F q).2,L w⟫ = w.1)
    (ht : p.1 ∈ Ioo 0 (2*d)) :
    ∃ G : E3 → Q, G (F p).1 = p ∧ ContDiffAt ℝ 1 G (F p).1 ∧
      (∀ᶠ q in 𝓝 p, G (F q).1 = q) ∧ ContDiffAt ℝ 2 (fun x => (G x).1) (F p).1 ∧
      ∀ᶠ x in 𝓝[S] (F p).1, (G x).1 ∈ Ioo 0 (2*d) ∧ (F (G x)).1 = x ∧
        gapBaseGradient S (fun y => (G y).1) x = (F (G x)).2 := by
  let X := fun y => (F y).1
  let V := fun y => (F y).2
  have hh (q : Q) (h : q.1 ∈ Ioo 0 (2*d)) : q.1 ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans h.1,h.2⟩
  have ht' : ∀ᶠ q : Q in 𝓝 p, q.1 ∈ Ioo 0 (2*d) :=
    continuousAt_fst.eventually (isOpen_Ioo.eventually_mem ht)
  have hc : ContDiffAt ℝ 1 F p := (hF _ (hh p ht) p.2).2
  have hm : ∀ᶠ q in 𝓝 p, X q ∈ S := ht'.mono fun q h => (hF _ (hh q h) q.2).1.1
  obtain ⟨G,hg,hG,hleft,hid,hY⟩ := flux_invert hs hp ho hc.fst hm (hreg p ht).1
  have hr : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ X q ∧ ∀ w, ⟪V q,fderiv ℝ X q w⟫ = w.1 :=
    ht'.mono fun q h => ⟨(hF _ (hh q h) q.2).2.fst.differentiableAt one_ne_zero,(hreg q h).2⟩
  have hC := flux_time_regular (V := V) hG hY (by rw [hg]; exact hc.snd) (by rwa [hg])
  refine ⟨G,hg,hG,hleft,hC,?_⟩
  have hg' : Tendsto G (𝓝[S] (X p)) (𝓝 p) := by
    have hh : Tendsto G (𝓝[S] (X p)) (𝓝 (G (F p).1)) := hG.continuousAt.continuousWithinAt
    rwa [hg] at hh
  have hi : ∀ᶠ x in 𝓝[S] (X p), ∀ᶠ z in 𝓝[S] x, X (G z) = z :=
    eventually_eventually_nhdsWithin.mpr hid
  filter_upwards [hg'.eventually ht', hg'.eventually hr, hi, hid, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hG.eventually (by simp)), nhdsWithin_le_nhds (hY.eventually (by simp))]
    with x htx hx he hxe hxs hgx hyx
  refine ⟨htx,hxe,?_⟩
  have hv : MassTangent S x (V (G x)) := by
    have hu := hF.position (hh _ htx) (G x).2
    exact ⟨_,_,hxe,hu.2.2.2.1,hu.2.2.1⟩
  have hd := hgx.differentiableAt one_ne_zero
  exact flux_gradient hs hxs hd.fst (hyx.differentiableAt (by decide)) he (flux_tangent hs hv)
    (flux_time_deriv hd hx.1 hx.2)

end RemovableSingularityLean.IntrinsicFlux
