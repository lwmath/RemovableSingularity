/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.LocalGeometry.SLJetScaling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# First derivative of the integrand on the graph normals

§4. The affine slice of area vectors has unit axial
component and hence stays away from zero. Homogeneity gives a joint
Hessian bound along every segment in this slice.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry
open scoped RealInnerProductSpace ContDiff
local notation "B" => ball (0 : E3) 1

theorem tube_wall_jet {F : E3 → E3 → ℝ} {n : E3} {L : ℝ} (hn : ‖n‖ = 1)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hu : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) :
    let W := B ×ˢ (closedBall (0 : E3) 3 ∩ {v : E3 | ⟪n,v⟫ = 1})
    ∀ z ∈ W, ∀ w ∈ W,
      ‖fderiv ℝ (Function.uncurry F) z - fderiv ℝ (Function.uncurry F) w‖ ≤
        (3 * L) * dist z w := by
  intro W z hz w hw
  have hconv : Convex ℝ W := (convex_ball _ _).prod
    ((convex_closedBall _ _).inter (convex_hyperplane (innerSL ℝ n).isLinear 1))
  have hband (u) (h : u ∈ W) : 1 ≤ ‖u.2‖ := by
    have he : ⟪n,u.2⟫ = 1 := h.2.2
    simpa only [he,hn,one_mul] using real_inner_le_norm n u.2
  have hhom (x) (hx : x ∈ B) (v : E3) (t : ℝ) (ht : 0 < t) :
      Function.uncurry F (x,t • v) = t * Function.uncurry F (x,v) := by
    simpa only [Function.uncurry_apply_pair,abs_of_pos ht] using hh x hx v t
  rw [dist_eq_norm]
  refine hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fderiv ℝ (Function.uncurry F)) ?_ ?_ hw hz
  · intro u h
    have hc := hf u.1 h.1 u.2 (norm_pos_iff.mp (one_pos.trans_le (hband u h)))
    exact (hc.fderiv_right (m := 2) le_rfl).differentiableAt (by decide)
  intro u h
  exact (slope_joint_derivatives isOpen_ball h.1 hhom hf (hu u.1 h.1) (hband u h)
    (mem_closedBall_zero_iff.mp h.2.1)).1

theorem tube_wall_vertical {F : E3 → E3 → ℝ} {x N : E3}
    (h : ContDiffAt ℝ 3 (Function.uncurry F) (x,N)) (v : E3) :
    fderiv ℝ (Function.uncurry F) (x,N) (0,v) = fderiv ℝ (F x) N v := by
  have hj := (hasFDerivAt_const (𝕜 := ℝ) x N).prodMk (hasFDerivAt_id N)
  have he := (h.differentiableAt (by decide)).hasFDerivAt.comp N hj
  exact (DFunLike.congr_fun he.fderiv v).symm

end RemovableSingularityLean.OneSidedCurvature
