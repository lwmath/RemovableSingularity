/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAngularGradient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Summing the angular cross terms

§4. Expand the projected normal in the ambient orthonormal
basis. The adjoint derivative applied to this expansion gives the
weighted gradient identity, including where the tilt vanishes.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The angular components recover the squared tilt and its cross
term pointwise. Each component is bounded by the tilt. -/
theorem tube_tilt_cross {S : Set E3} {x e : E3} {g w : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hg : defines_surface_at 2 g S x)
    (he : ‖e‖ = 1) (hw : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) :
    let v := fun y => svProj (leafNormal (graphHeight e w) y) (leafNormal g y)
    let c := fun i y => ⟪b₃ i,v y⟫
    let f := tubeTilt S e w
    (∑ i, (c i x) ^ 2) = (f x) ^ 2 ∧
    (∑ i, (c i x) • gapBaseGradient S (c i) x) = f x • gapBaseGradient S f x ∧
    ∀ i, |c i x| ≤ f x := by
  intro v c f
  obtain ⟨hrep,_,hgrad,hcomp⟩ := tube_angular_gradient hs hx hg he hw
  have hf : f x = ‖v x‖ := hrep.eq_of_nhdsWithin hx
  refine ⟨?_,?_,?_⟩
  · rw [hf]
    exact (b₃).sum_sq_inner_right (v x)
  · let L := (svProj (leafNormal g x)).comp (fderiv ℝ v x).adjoint
    have hc (i) : gapBaseGradient S (c i) x = L (b₃ i) := hcomp (b₃ i)
    have hsum : (∑ i, (c i x) • gapBaseGradient S (c i) x) = L (v x) := by
      simpa only [hc, c, map_sum, map_smul] using congrArg L ((b₃).sum_repr' (v x))
    rw [hsum, hf]
    by_cases hv : v x = 0
    · rw [hv, norm_zero, zero_smul, map_zero]
    have hp := norm_pos_iff.mpr hv
    have hd : gapBaseGradient S f x = L (‖v x‖⁻¹ • v x) :=
      hgrad (show 0 < f x by rw [hf]; exact hp)
    rw [hd, map_smul, smul_inv_smul₀ hp.ne']
  · intro i
    rw [hf]
    exact (abs_real_inner_le_norm (b₃ i) (v x)).trans_eq (by
      rw [(b₃).orthonormal.1 i, one_mul])

end RemovableSingularityLean.OneSidedCurvature
