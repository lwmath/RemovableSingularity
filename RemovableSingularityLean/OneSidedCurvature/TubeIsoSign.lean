/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
public import RemovableSingularityLean.OneSidedCurvature.TubeAngularGradient
import RemovableSingularityLean.OneSidedCurvature.TubeFluxEstimate
import RemovableSingularityLean.OneSidedCurvature.TubeEnergySign

/-!
# Changing the defining equation in the projected tilt

The vertical Hessian is unchanged. The tilt vector and the tangential
part of its adjoint derivative acquire the same sign. The comparison
uses scalar components on the surface, so it only requires agreement
of the signed normals along the surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

theorem tube_iso_sign {F : E3 → E3 → ℝ} {S : Set E3} {x e : E3} {g k w : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (hk : defines_surface_at 2 k S x)
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (he : ‖e‖ = 1)
    (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) :
    let N := leafNormal (graphHeight e w)
    let v := fun f y => svProj (N y) (leafNormal f y)
    let L := fun f => (svProj (leafNormal f x)).comp (ContinuousLinearMap.adjoint (D (v f) x))
    joP F (x,leafNormal g x) = joP F (x,leafNormal k x) ∧
      ((v g x = v k x ∧ L g = L k) ∨ (v g x = -v k x ∧ L g = -L k)) := by
  intro N v L
  have hn : leafNormal g =ᶠ[𝓝[S] x] leafNormal k ∨ leafNormal g =ᶠ[𝓝[S] x] -leafNormal k :=
    gap_normal_eventuallyEq_or_neg hx
      (gap_local_normal_eventually hg).self_of_nhds.1.continuousAt.continuousWithinAt
      (gap_local_normal_eventually hk).self_of_nhds.1.continuousAt.continuousWithinAt
      (tube_energy_normal hg) (tube_energy_normal hk)
  let q := fun (f : E3 → ℝ) (t y : E3) => ⟪t,v f y⟫
  have hL {f : E3 → ℝ} (hf : defines_surface_at 2 f S x) (t : E3) :
      gapBaseGradient S (q f t) x = L f t :=
    (tube_angular_gradient hs hx hf he hw).2.2.2 t
  have hc {u z : E3 → ℝ} (h : u =ᶠ[𝓝[S] x] z) :
      gapBaseGradient S u x = gapBaseGradient S z x := by
    simp only [gapBaseGradient, gapTangentialGradient, gradientWithin, h.fderivWithin_eq_of_mem hx]
  rcases hn with h | h
  · have hv : v g =ᶠ[𝓝[S] x] v k := h.mono fun y hy => congrArg (svProj (N y)) hy
    refine ⟨by rw [h.self_of_nhdsWithin hx], Or.inl ⟨hv.self_of_nhdsWithin hx, ?_⟩⟩
    refine ContinuousLinearMap.ext fun t => ?_
    rw [← hL hg, ← hL hk]
    exact hc (hv.mono fun y hy => congrArg (fun z => ⟪t,z⟫) hy)
  have hv : v g =ᶠ[𝓝[S] x] -v k := by
    filter_upwards [h] with y hy
    simp only [v, hy, Pi.neg_apply, map_neg]
  refine ⟨?_, Or.inr ⟨hv.self_of_nhdsWithin hx, ?_⟩⟩
  · rw [h.self_of_nhdsWithin hx, Pi.neg_apply, tube_hessian_even hh]
  refine ContinuousLinearMap.ext fun t => ?_
  rw [neg_apply, ← hL hg, ← hL hk, ← tube_energy_neg hx hg]
  apply hc
  filter_upwards [hv] with y hy
  simp only [q, hy, Pi.neg_apply, inner_neg_right]

end RemovableSingularityLean.OneSidedCurvature
