/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLocal
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Normal derivatives in the tangent frame

§5. The derivative of the unit normal is tangent.
Use the symmetry of the shape matrix to pass from the input-first
convention to columns.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Vec" => Fin 2 → ℝ

open Filter Topology FiniteGenus

theorem flux_normal_column {g : E3 → ℝ} {S : Set E3} {x : E3} {e : Fin 2 → E3}
    (hg : defines_surface_at 2 g S x) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪gapLocalNormal g x,e i⟫ = 0)
    (ha : (higherAmbientShape (gapLocalNormal g) x e).IsSymm) (i : Fin 2) :
    let N := gapLocalNormal g
    let A := higherAmbientShape N x e
    fderiv ℝ N x (e i) = A 0 i • e 0 + A 1 i • e 1 := by
  intro N A
  have hn := gap_local_normal_eventually hg
  have hd : DifferentiableAt ℝ N x := hn.self_of_nhds.1.differentiableAt one_ne_zero
  have hc : (fun y => ⟪N y,N y⟫) =ᶠ[𝓝 x] Function.const E3 (1 : ℝ) := by
    filter_upwards [hn] with y hy
    rw [real_inner_self_eq_norm_sq,show ‖N y‖ = 1 from hy.2.1,one_pow,Function.const_apply]
  have hu : ⟪N x,fderiv ℝ N x (e i)⟫ = 0 := by
    have h := fderiv_inner_apply ℝ hd hd (e i)
    rw [hc.fderiv_eq,fderiv_const,real_inner_comm (N x)] at h
    change (0 : ℝ) = _ at h
    linarith only [h]
  have heq := jo_dual_expand hn.self_of_nhds.2.1 ht ht
    (orthonormal_iff_ite.mp he) (fderiv ℝ N x (e i))
  have hm (j) : ⟪e j,fderiv ℝ N x (e i)⟫ = A j i :=
    (real_inner_comm _ _).trans (ha.apply j i)
  rw [Fin.sum_univ_two,hm,hm,hu,zero_smul,sub_zero] at heq
  exact heq.symm

end RemovableSingularityLean.IntrinsicFlux
