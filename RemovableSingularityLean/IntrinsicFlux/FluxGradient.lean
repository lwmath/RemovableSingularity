/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
public import RemovableSingularityLean.OneSidedCurvature.MassFlowChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Tangential gradient of a polar inverse branch

§5. The derivative of the reconstructed position is the identity
on the tangent plane. The terminal velocity therefore represents the
differential of the length branch on that plane.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem flux_tangent {S : Set E3} {v x : E3} (hs : embedded_surface S)
    (ht : MassTangent S x v) : v ∈ tangentConeAt ℝ S x := by
  obtain ⟨β,s,rfl,hβ,hm⟩ := ht
  have hx := hm.self_of_nhds
  obtain ⟨g,hg⟩ := hs _ hx
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp),SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  apply (ho v).mp
  have hz : g ∘ β =ᶠ[𝓝 s] Function.const ℝ (0 : ℝ) :=
    (hm.and (hβ.continuousAt.eventually hg.2.2)).mono fun _ hz => hz.2.mp hz.1
  have hc : ContDiffAt ℝ 2 g (β s) := hg.1.contDiffAt
  have hd := (hc.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hβ
  exact hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hz)

theorem flux_gradient {S : Set E3} {u : E3 → ℝ} {Y : E3 → E3} {v x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hu : DifferentiableAt ℝ u x)
    (hY : DifferentiableAt ℝ Y x) (hid : ∀ᶠ z in 𝓝[S] x, Y z = z)
    (ht : v ∈ tangentConeAt ℝ S x) (he : ∀ w, fderiv ℝ u x w = ⟪v,fderiv ℝ Y x w⟫) :
    gapBaseGradient S u x = v := by
  have hi : HasFDerivWithinAt Y (ContinuousLinearMap.id ℝ E3) S x :=
    (hasFDerivWithinAt_id (𝕜 := ℝ) (s := S) (x := x)).congr_of_eventuallyEq
      hid (hid.self_of_nhdsWithin hx)
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have htan (w : E3) : w ∈ tangentConeAt ℝ S x ↔ ⟪gapLocalNormal g x,w⟫ = 0 := by
    rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp),SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hp (w : E3) (hw : w ∈ tangentConeAt ℝ S x) : ⟪gapBaseGradient S u x,w⟫ = ⟪v,w⟫ := by
    have hw' : fderiv ℝ Y x w = w := hY.hasFDerivAt.hasFDerivWithinAt.unique_on hi hw
    rw [higher_gradient_local hs hx hg hu,inner_sub_left,real_inner_smul_left,
      (htan w).mp hw,mul_zero,sub_zero,inner_gradient_left,he,hw']
  have hw : gapBaseGradient S u x - v ∈ tangentConeAt ℝ S x := by
    rw [htan,inner_sub_right,(htan v).mp ht,higher_gradient_local hs hx hg hu,
      inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,
      mul_one,sub_self,sub_zero]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [inner_sub_left,hp _ hw,sub_self]

end RemovableSingularityLean.IntrinsicFlux
