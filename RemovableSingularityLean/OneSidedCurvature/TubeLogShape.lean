/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.LocalGeometry.LogGapNormalEnergySign
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Shape in a local defining equation for logarithmic tests

§4. The prescribed normal and a local defining normal
agree along the surface. Projection puts the derivative arguments in
the tangent cone, where the ambient and relative derivatives agree.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria

theorem tube_log_shape {S W : Set E3} {N : E3 → E3} {g : E3 → ℝ} {x : E3}
    (ho : IsOpen W) (hx : x ∈ S ∩ W) (hg : defines_surface_at 2 g S x)
    (he : N =ᶠ[𝓝[S] x] leafNormal g) :
    svShape (S ∩ W) N x = (fderiv ℝ (leafNormal g) x).comp (svProj (leafNormal g x)) := by
  obtain ⟨hc,hn,_,ht⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have hd : DifferentiableAt ℝ (leafNormal g) x := hc.differentiableAt one_ne_zero
  rw [svShape,fderivWithin_inter (ho.mem_nhds hx.2),he.fderivWithin_eq_of_mem hx.1,
    he.self_of_nhdsWithin hx.1]
  apply ContinuousLinearMap.ext
  intro v
  have hv : svProj (leafNormal g x) v ∈ tangentConeAt ℝ S x := by
    rw [gap_tangentConeAt_eq hx.1 hg hn (fun z => (ht z).mp),SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact tube_proj_tangent hn v
  exact hd.differentiableWithinAt.hasFDerivWithinAt.unique_on hd.hasFDerivAt.hasFDerivWithinAt hv

end RemovableSingularityLean.OneSidedCurvature
