/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Normal and shape in a level set chart

§4. Differentiating the level equation proves tangency
of the coordinate vectors. The derivative of the unit normal on these
vectors agrees with the ambient projected shape. This description uses
the same normal and shape on both sides of the comparison.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem tube_aff_level {X : Plane → E3} {g : E3 → ℝ} {x : Plane}
    (hc : ContDiffAt ℝ 2 X x) (hg : ContDiffAt ℝ 2 g (X x))
    (hp : gradient g (X x) ≠ 0) (hz : ∀ᶠ y in 𝓝 x, g (X y) = 0) :
    let N := leafNormal g ∘ X
    let A := fun y => (D (leafNormal g) (X y)).comp (svProj (N y))
    ContDiffAt ℝ 1 N x ∧ ‖N x‖ = 1 ∧ (∀ v, ⟪N x,D X x v⟫ = 0) ∧ ContinuousAt A x ∧
      (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v,w⟫ = ⟪v,A x w⟫) ∧ A x (N x) = 0 := by
  intro N A
  have hd := jo_grad_contdiff hg
  have hn : ContDiffAt ℝ 1 (leafNormal g) (X x) :=
    ((hd.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hd
  have hN : ContDiffAt ℝ 1 N x := hn.comp x (hc.of_le (by decide))
  have hu : ‖N x‖ = 1 := NormedSpace.norm_normalize hp
  have hX : DifferentiableAt ℝ X x := hc.differentiableAt (by decide)
  have ht (v) : ⟪N x,D X x v⟫ = 0 := by
    have he : g ∘ X =ᶠ[𝓝 x] fun _ => 0 := hz
    have hj := fderiv_comp x (hg.differentiableAt (by decide)) hX
    change ⟪‖gradient g (X x)‖⁻¹ • gradient g (X x),D X x v⟫ = 0
    rw [real_inner_smul_left,inner_gradient_left,← ContinuousLinearMap.comp_apply,← hj,
      he.fderiv_eq,fderiv_fun_const,Pi.zero_apply,zero_apply,mul_zero]
  refine ⟨hN,hu,ht,?_,?_,tube_shape_symmetric hg hp,?_⟩
  · have hP : ContDiffAt ℝ 1 (fun y => svProj (N y)) x :=
      contDiffAt_const.sub (((innerSL ℝ (E := E3)).contDiff.contDiffAt.comp x hN).smulRight hN)
    exact ((hn.continuousAt_fderiv one_ne_zero).comp hc.continuousAt).clm_comp hP.continuousAt
  · intro i
    have hproj : svProj (N x) (D X x (b i)) = D X x (b i) := by
      change D X x (b i) - ⟪N x,D X x (b i)⟫ • N x = _
      rw [ht,zero_smul,sub_zero]
    change D (leafNormal g) (X x) (svProj (N x) (D X x (b i))) = D (leafNormal g ∘ X) x (b i)
    rw [hproj,fderiv_comp x (hn.differentiableAt one_ne_zero) hX,ContinuousLinearMap.comp_apply]
  change D (leafNormal g) (X x) (N x - ⟪N x,N x⟫ • N x) = 0
  rw [real_inner_self_eq_norm_sq,hu,one_pow,one_smul,sub_self,map_zero]

end RemovableSingularityLean.OneSidedCurvature
