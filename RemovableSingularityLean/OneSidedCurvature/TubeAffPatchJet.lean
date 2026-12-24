/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.LocalGeometry.SVPairField
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuity of the affine comparison data in surface coordinates

§4. The reciprocal frame lifts the tangent directions
into the chart. The shape and the projected component gradient can
thus be evaluated continuously without choosing ambient extensions
of the surface normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {M : Set E3} {N : E3 → E3}

/-- The derivative of the chart normal composed with the reciprocal
lift agrees with the surface shape on the whole open disk. -/
theorem tube_aff_patch_shape (p : SVPatch M N) :
    ContinuousOn (svShape M N ∘ p.X) (ball 0 p.r) := by
  let A := fun x => (D (N ∘ p.X) x).comp (svLift p.X x)
  have hc : ContinuousOn A (ball 0 p.r) := by
    intro x hx
    have h := ball_subset_closedBall hx
    have ht (i) := p.ht x h (b i)
    have hY := (jo_dual (p.hc x h) (p.hi x h) ht).1
    have hL : ContDiffAt ℝ 1 (svLift p.X) x := by
      unfold svLift
      exact ContDiffAt.sum fun i _ =>
        ((innerSL ℝ (E := E3)).contDiff.contDiffAt.comp x (hY i)).smulRight contDiffAt_const
    exact (((p.hN x h).continuousAt_fderiv one_ne_zero).clm_comp
      hL.continuousAt).continuousWithinAt
  refine hc.congr ?_
  intro x hx
  have h := ball_subset_closedBall hx
  have ht (i) := p.ht x h (b i)
  apply sv_shape_eq p hx (T := A x)
  · intro i
    rw [show A x = (D (N ∘ p.X) x).comp (svLift p.X x) from rfl,
      ContinuousLinearMap.comp_apply,sv_lift_basis (N := N ∘ p.X) (p.hc x h) (p.hi x h) ht]
  have hY := (jo_dual (p.hc x h) (p.hi x h) ht).2.1
  have ho (i) : ⟪joDual p.X i x,N (p.X x)⟫ = 0 := (real_inner_comm _ _).trans (hY i)
  simp only [A,ContinuousLinearMap.comp_apply,svLift,sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,ho,zero_smul,Finset.sum_const_zero,map_zero]

theorem tube_aff_patch_jet (p : SVPatch M N) (t : E3) {e : E3} {w : E3 → ℝ}
    (he : ‖e‖ = 1) (hw : ∀ x ∈ M, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e)) :
    let v := fun y => ⟪t,svProj (leafNormal (graphHeight e w) y) (N y)⟫
    (∀ x ∈ ball 0 p.r, ContDiffAt ℝ 1 (v ∘ p.X) x) ∧
      ContinuousOn (svShape M N ∘ p.X) (ball 0 p.r) ∧
      ContinuousOn (svJet M N v ∘ p.X) (ball 0 p.r) := by
  intro v
  have hv (x) (hx : x ∈ ball 0 p.r) : ContDiffAt ℝ 1 (v ∘ p.X) x := by
    have h := ball_subset_closedBall hx
    have hc : ContDiffAt ℝ 2 (graphHeight e w) (p.X x) := by
      let L := innerSL ℝ e
      let P : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - L.smulRight e
      have hw' : ContDiffAt ℝ 2 w (P (p.X x)) := hw _ (p.hmem x h)
      exact L.contDiff.contDiffAt.sub (hw'.comp _ P.contDiff.contDiffAt)
    have hp : gradient (graphHeight e w) (p.X x) ≠ 0 := by
      have hu : ⟪gradient (graphHeight e w) (p.X x),e⟫ = 1 := inner_gradient_left.trans
        (leaf_axial_derivative (graphHeight_translate he w) (hc.differentiableAt (by decide)))
      intro hz
      rw [hz,inner_zero_left] at hu
      exact zero_ne_one hu
    have hg := jo_grad_contdiff hc
    have hm : ContDiffAt ℝ 1 (leafNormal (graphHeight e w)) (p.X x) :=
      ((hg.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hg
    have hR := hm.comp x ((p.hc x h).of_le (by decide))
    have hN := p.hN x h
    exact contDiffAt_const.inner ℝ (hN.sub ((hR.inner ℝ hN).smul hR))
  refine ⟨hv,tube_aff_patch_shape p,?_⟩
  have hu : ContinuousOn (v ∘ p.X) (ball 0 p.r) := fun x hx =>
    (hv x hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn (svGrad p.X (v ∘ p.X)) (ball 0 p.r) := by
    unfold svGrad
    refine continuousOn_finsetSum _ fun i _ => ?_
    intro x hx
    have h := ball_subset_closedBall hx
    have hY := (jo_dual (p.hc x h) (p.hi x h) (fun j => p.ht x h (b j))).1 i
    have hD := (hv x hx).continuousAt_fderiv one_ne_zero
    exact ((hD.clm_apply continuousAt_const).smul hY.continuousAt).continuousWithinAt
  refine (hu.prodMk hg).congr ?_
  intro x hx
  exact sv_jet_chart p hx ((hv x hx).differentiableAt one_ne_zero)

end RemovableSingularityLean.OneSidedCurvature
