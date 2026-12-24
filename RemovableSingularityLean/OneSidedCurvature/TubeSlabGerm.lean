/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.Foundations.Localization

/-!
# Tilt and the reference graph under restriction

§4. Use one local defining equation on both surfaces to
identify their tilt. For the reference graph, each variation window
sees exactly the same deformed surface after restriction.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

theorem tube_slab_germ {S T : Set E3} {x e : E3} {w : E3 → ℝ}
    (hs : embedded_surface S) (ht : embedded_surface T) (hx : x ∈ T)
    (hsub : T ⊆ S) (ho : T ∈ 𝓝[S] x) (he : ‖e‖ = 1)
    (hw : ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e)) :
    tubeTilt T e w x = tubeTilt S e w x := by
  obtain ⟨O,hO,hOT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ho
  have heq : S =ᶠ[𝓝 x] T := by
    filter_upwards [hO] with z hz
    exact ⟨fun h => hOT ⟨hz,h⟩,fun h => hsub h⟩
  let Q : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ e).smulRight e
  have hd : DifferentiableAt ℝ (graphHeight e w) x :=
    (innerSL ℝ e).differentiableAt.sub
      ((hw.differentiableAt (by decide)).comp (f := Q) x Q.differentiableAt)
  obtain ⟨g,hg⟩ := hs x (hsub hx)
  have hn := (graph_height_reference_normal he hd).2.2.1
  rw [tubeTilt,tubeTilt,hn,higher_gradient_local ht hx (hg.congr heq) hd,
    higher_gradient_local hs (hsub hx) hg hd]

theorem tube_slab_reference {F : E3 → E3 → ℝ} {U V : Set E3} {h : E3 → ℝ}
    (hvu : V ⊆ U) (href : stationary F {y ∈ U | h y = 0} U) :
    stationary F {y ∈ V | h y = 0} V := by
  intro X hx A ha hk hav hs
  obtain ⟨ε,Φ,e,hε,hφ,hf,hen,hg⟩ := href X hx A ha hk (hav.trans hvu) hs
  refine ⟨ε,Φ,e,hε,hφ,hf,?_,hg⟩
  intro t htime
  have heA : {y ∈ U | h y = 0} ∩ A = {y ∈ V | h y = 0} ∩ A := by
    ext z
    exact ⟨fun hz => ⟨⟨hav (subset_closure hz.2),hz.1.2⟩,hz.2⟩,
      fun hz => ⟨⟨hvu hz.1.1,hz.1.2⟩,hz.2⟩⟩
  have he : (Φ t '' {y ∈ U | h y = 0}) ∩ A = (Φ t '' {y ∈ V | h y = 0}) ∩ A := by
    rw [variation_flow_inter hx hφ hf hs htime,variation_flow_inter hx hφ hf hs htime,heA]
  refine (hen t htime).congr_surface fun x hxa => ?_
  filter_upwards [ha.mem_nhds hxa] with y hya
  simpa only [mem_inter_iff,hya,and_true] using Set.ext_iff.mp he y

end RemovableSingularityLean.OneSidedCurvature
