/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxUnique
public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Local regularity of a smooth radius branch

§5. Project the ambient gradient in a
local normal chart. The projected vector and its quarter turn give
a C¹ frame extension. A local C¹ representative suffices for
continuity of the tangential gradient on the surface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace

theorem flux_branch_smooth {S : Set E3} {s u : E3 → ℝ} {x : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hu : ContDiffAt ℝ 2 u x)
    (ha : ∀ᶠ y in 𝓝[S] x, s y = u y ∧ fluxDirection S s y = gapBaseGradient S u y ∧
      ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1)
    {g : E3 → ℝ} (hg : defines_surface_at 2 g S x) :
    ∃ v : E3 → E3, ContDiffAt ℝ 1 v x ∧ v =ᶠ[𝓝[S] x] fluxDirection S s ∧ ‖v x‖ = 1 ∧
      ⟪gapLocalNormal g x,v x⟫ = 0 ∧
      ContDiffAt ℝ 1 (fun y => ((y,gapLocalNormal g y),
        fluxOrientedFrame (gapLocalNormal g y) (v y))) x := by
  let N := gapLocalNormal g
  let v := fun y => gradient u y - ⟪N y,gradient u y⟫ • N y
  have hN := gap_local_normal_eventually hg
  have hn : ContDiffAt ℝ 1 N x := hN.self_of_nhds.1
  have hgrad : ContDiffAt ℝ 1 (gradient u) x :=
    (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
      (hu.fderiv_right (m := 1) (by decide))
  have hv : ContDiffAt ℝ 1 v x := hgrad.sub ((hn.inner ℝ hgrad).smul hn)
  have he : v =ᶠ[𝓝[S] x] gapBaseGradient S u := by
    filter_upwards [self_mem_nhdsWithin,ha,hN.filter_mono nhdsWithin_le_nhds] with y hy h h'
    exact (higher_gradient_local hs hy h'.2.2.1 (h.2.2.1.differentiableAt (by decide))).symm
  refine ⟨v,hv,he.trans (ha.mono fun _ h => h.2.1.symm),?_,?_,?_⟩
  · rw [he.self_of_nhdsWithin hx,(ha.self_of_nhdsWithin hx).2.2.2]
  · have hn' : ‖N x‖ = 1 := hN.self_of_nhds.2.1
    change ⟪N x,gradient u x - ⟪N x,gradient u x⟫ • N x⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn',one_pow,
      mul_one,sub_self]
  refine (contDiffAt_id.prodMk hn).prodMk (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact hv
  exact (tubeCrossL.contDiff.contDiffAt.comp x hn).clm_apply hv

theorem flux_branch_gradient_continuous {S : Set E3} {x : E3} (hs : embedded_surface S)
    (hx : x ∈ S) {Y Z : E3 → ℝ} (hZ : ContDiffAt ℝ 1 Z x) (he : Y =ᶠ[𝓝[S] x] Z) :
    ContinuousWithinAt (gapBaseGradient S Y) S x := by
  obtain ⟨g,hg⟩ := hs x hx
  have hN := gap_local_normal_eventually hg
  have hn : ContinuousWithinAt (gapLocalNormal g) S x :=
    hN.self_of_nhds.1.continuousAt.continuousWithinAt
  have hd : ContinuousWithinAt (gradient Z) S x :=
    ((toDual ℝ E3).symm.continuous.continuousAt.comp
      (hZ.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  refine (hd.sub ((hn.inner (𝕜 := ℝ) hd).smul hn)).congr_of_eventuallyEq_of_mem ?_ hx
  have hloc : ∀ᶠ y in 𝓝[S] x, Y =ᶠ[𝓝[S] y] Z := eventually_eventually_nhdsWithin.mpr he
  filter_upwards [self_mem_nhdsWithin,hloc,hN.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (hZ.eventually (by simp))] with y hy hyz hyN hz
  have heq : gapBaseGradient S Y y = gapBaseGradient S Z y := by
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,hyz.fderivWithin_eq_of_mem hy]
  exact heq.trans (higher_gradient_local hs hy hyN.2.2.1 (hz.differentiableAt one_ne_zero))

end RemovableSingularityLean.IntrinsicFlux
