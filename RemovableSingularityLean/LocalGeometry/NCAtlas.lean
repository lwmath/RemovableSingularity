/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A smooth chart containing the closed unit ball

§2. Translate and dilate within a chart around the
chosen point. The whole closed unit ball then lies in the target
and its inverse image stays in the prescribed open set.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter
open scoped ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {x : N} {W : Set N}

/-- Center a smooth chart at the chosen point and normalize its scale. -/
theorem nc_atlas (ho : IsOpen W) (hx : x ∈ W) :
    ∃ e : OpenPartialHomeomorph N E3, e ∈ IsManifold.maximalAtlas I₃ ∞ N ∧
      x ∈ e.source ∧ e x = 0 ∧ closedBall (0 : E3) 1 ⊆ e.target ∧
      e.symm '' closedBall (0 : E3) 1 ⊆ W := by
  let c := chartAt E3 x
  have hc : c ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x
  have hcx : x ∈ c.source := mem_chart_source E3 x
  obtain ⟨t,ht,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.image_mem_nhds hcx (inter_mem (c.open_source.mem_nhds hcx) (ho.mem_nhds hx)))
  let A : E3 ≃ₜ E3 := (Homeomorph.smulOfNeZero t ht.ne').trans (Homeomorph.addLeft (c x))
  let e := c.transHomeomorph A.symm
  have hA (y : E3) (hy : y ∈ closedBall (0 : E3) 1) :
      A y ∈ c.target ∧ c.symm (A y) ∈ W := by
    have hm : A y ∈ closedBall (c x) t := by
      change c x + t • y ∈ closedBall (c x) t
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.mp hy)
    obtain ⟨u,hu,hu'⟩ := hs hm
    rw [← hu', c.left_inv hu.1]
    exact ⟨c.map_source hu.1,hu.2⟩
  refine ⟨e,?_,hcx,?_,fun y hy => (hA y hy).1,?_⟩
  · have ha : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul t)
    have ha' : ContDiff ℝ ∞ A.symm :=
      ((contDiff_const (c := -c x)).add contDiff_id).const_smul t⁻¹
    apply e.mem_maximalAtlas_of_contMDiffOn
    · exact ha'.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp ha.contMDiff.contMDiffOn
        (fun _ hy => hy)
  · change t⁻¹ • (-c x + c x) = 0
    rw [neg_add_cancel,smul_zero]
  · rintro _ ⟨y,hy,rfl⟩
    exact (hA y hy).2

end RemovableSingularityLean.LocalGeometry
