/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Derivative of the chosen unit normal along a surface arc

§5. The arc velocity lies in the tangent plane,
where the derivative of the local normal agrees with the prescribed
shape operator. Reversing the base normal preserves the norm bound.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped RealInnerProductSpace

theorem flux_arc_normal {S : Set E3} {γ : ℝ → E3} {ν : E3 → E3} {v : E3} {t : ℝ}
    (hs : embedded_surface S) (hγ : HasDerivAt γ v t) (hm : ∀ᶠ u in 𝓝 t, γ u ∈ S)
    (hν : ContinuousWithinAt ν S (γ t) ∧ ∀ᶠ y in 𝓝[S] (γ t), euclideanUnitNormal S y (ν y)) :
    HasDerivAt (ν ∘ γ) (svShape S ν (γ t) v) t ∧
      ‖svShape S ν (γ t) v‖ ≤ gapBaseCurvature S (γ t) * ‖v‖ := by
  have hx := hm.self_of_nhds
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx hν.1 hν.2
  obtain ⟨hc,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hv : v ∈ tangentConeAt ℝ S (γ t) := flux_tangent hs ⟨γ,t,rfl,hγ,hm⟩
  have hp : svProj (gapLocalNormal g (γ t)) v = v := by
    rw [gap_tangentConeAt_eq hx hg hn (fun z => (ho z).mp),SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
    change v - ⟪gapLocalNormal g (γ t),v⟫ • gapLocalNormal g (γ t) = v
    rw [hv,zero_smul,sub_zero]
  have hd := hc.differentiableAt one_ne_zero
  have hshape : svShape S ν (γ t) v = fderiv ℝ (gapLocalNormal g) (γ t) v := by
    rw [svShape,ContinuousLinearMap.comp_apply,he.self_of_nhdsWithin hx,hp,
      he.fderivWithin_eq_of_mem hx]
    exact (hd.differentiableWithinAt (s := S)).hasFDerivWithinAt.unique_on
      hd.hasFDerivAt.hasFDerivWithinAt hv
  rw [hshape]
  constructor
  · have ht : Tendsto γ (𝓝 t) (𝓝[S] (γ t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hγ.continuousAt,hm⟩
    exact (hd.hasFDerivAt.comp_hasDerivAt t hγ).congr_of_eventuallyEq (ht.eventually he)
  have h := norm_gapTangentialShape_le S (gapBaseNormal S (γ t)) (γ t) v
  unfold svProj at hp
  rcases tube_local_shape hs hx hg with ⟨_,hs'⟩ | ⟨_,hs'⟩
  · rw [hs',ContinuousLinearMap.comp_apply,hp] at h
    exact h
  rw [hs',neg_apply,norm_neg,ContinuousLinearMap.comp_apply,hp] at h
  exact h

end RemovableSingularityLean.IntrinsicFlux
