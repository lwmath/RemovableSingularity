/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarTrace
public import RemovableSingularityLean.IntrinsicFlux.FluxFullRay
import RemovableSingularityLean.IntrinsicFlux.FluxAngularRate
import RemovableSingularityLean.IntrinsicFlux.FluxFrame
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Divergence of the radial velocity on a polar branch

§5. The velocity is C¹ in the inverse chart. Differentiate the
angular Gram identity in time and divide by the squared angular length.
Only the differential of the flow and the Jacobi equation are needed.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

theorem flux_divergence {S U : Set E3} {A : Q → E3 × E3} {d δ t θ : ℝ}
    {j m : ℝ → ℝ} {G : E3 → Q}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (ht : t ∈ Ioo 0 (2*d))
    (hG : ContDiffAt ℝ 1 G (A (t,θ)).1) (h₀ : G (A (t,θ)).1 = (t,θ))
    (hi : ∀ᶠ q in 𝓝 (t,θ), G (A q).1 = q)
    (hjac : ∀ r ∈ Ico 0 (2*d),
      let L := fderiv ℝ (fun y => (A y).1) (r,θ)
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
      ⟪L (0,1), L (0,1)⟫ = j r ^ 2 ∧ HasDerivAt j (m r) r ∧ r/2 ≤ j r)
    {e : E3 → E3} (he : (fun y => (A (G y)).2) =ᶠ[𝓝[S] (A (t,θ)).1] e) :
    fluxHasDiv S e (A (t,θ)).1 (m t / j t) := by
  let V := (A (t,θ)).2
  let W := (massAngular A (t,θ)).1
  have hh (r) (h : r ∈ Ioo 0 (2*d)) : r ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans h.1,h.2⟩
  have hw (r) (h : r ∈ Ioo 0 (2*d)) :
      fderiv ℝ (fun y => (A y).1) (r,θ) (0,1) = (massAngular A (r,θ)).1 := by
    have hf := ((hA r (hh r h) θ).2.differentiableAt one_ne_zero).hasFDerivAt
    rw [show fderiv ℝ (fun y => (A y).1) (r,θ) = _ from hf.fst.fderiv]
    rfl
  obtain ⟨hv,ho',hw',hj,hj'⟩ := hjac t ⟨ht.1.le,ht.2⟩
  have hpos := hA.position (hh t ht) θ
  rw [hpos.2.2.2.2.2] at hv ho'
  rw [hw t ht] at hw' ho'
  have hV : MassTangent S (A (t,θ)).1 V :=
    ⟨_,_,rfl,hpos.2.2.2.1,hpos.2.2.1⟩
  have hW : MassTangent S (A (t,θ)).1 W := by
    have hθ : HasDerivAt (fun φ => (t,φ)) (0,1) θ :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    have hD := ((hA t (hh t ht) θ).2.differentiableAt one_ne_zero).hasFDerivAt
    exact ⟨_,θ,rfl,(hD.comp_hasDerivAt θ hθ).fst,
      Eventually.of_forall (fun φ => (hA t (hh t ht) φ).1.1)⟩
  obtain ⟨hd,hr,ha⟩ := flux_frame hA isOpen_Ioo (hh t ht) hG h₀ hi
  refine flux_polar_trace hs (hA t (hh t ht) θ).1.1 ((half_pos ht.1).trans_le hj')
    (flux_tangent hs hV) (flux_tangent hs hW) hv hw' ho' hd he hr ?_
  rw [ha]
  refine flux_angular_rate hA isOpen_Ioo hs hp ho (hh t ht) θ hj ?_
  filter_upwards [isOpen_Ioo.eventually_mem ht] with r h
  rw [← hw r h]
  exact (hjac r ⟨h.1.le,h.2⟩).2.2.1

end RemovableSingularityLean.IntrinsicFlux
