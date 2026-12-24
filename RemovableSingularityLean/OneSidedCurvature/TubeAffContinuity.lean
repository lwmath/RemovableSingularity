/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffMoving
import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import RemovableSingularityLean.LocalGeometry.JOJoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuity of the affine flux and source

§4. The source depends on the tangent frame only through
a trace. Evaluating this trace in the reciprocal chart frame allows
the orthonormal frame to be chosen independently at each point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {X N : Plane → E3}
  {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3} {r : ℝ}

local notation "Z" => (fun y => (X y, N y))
local notation "Disk" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

/-- Both coefficients of the moving equation are continuous on the
open disk, even for an arbitrary pointwise tangent orthonormal frame. -/
theorem tube_aff_continuous_frame
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    {Y : Plane → E3} (hY : ∀ x ∈ Disk, ContDiffAt ℝ 1 Y x)
    (hA : ContinuousOn A Disk)
    (hframe : ∀ x ∈ Disk, Orthonormal ℝ (f x) ∧ ∀ i, ⟪N x,f x i⟫ = 0) :
    let c := fun j y => ⟪b₃ j,Y y⟫
    let W := fun x => ∑ j, tubeAffZ F (Z x) (b₃ j) (c j x) (svGrad X (c j) x)
    let g := fun x => ∑ j, tubeAffG F (Z x) (A x) (f x) (b₃ j) (c j x) (svGrad X (c j) x)
    ContinuousOn W Disk ∧ ContinuousOn g Disk := by
  intro c W g
  let J := Function.uncurry F
  have hZ : ContinuousOn Z Disk := fun x hx =>
    ((hc x (ball_subset_closedBall hx)).continuousAt.prodMk
      (hN x (ball_subset_closedBall hx)).continuousAt).continuousWithinAt
  have hP : ContinuousOn (fun x => joP F (Z x)) Disk := fun x hx =>
    (joP_diff (hg x (ball_subset_closedBall hx))).continuousAt.comp_continuousWithinAt
      (f := Z) (hZ x hx)
  have hC (a) : ContinuousOn (fun x => tubeAffC F a (Z x)) Disk := fun x hx =>
    (tube_aff_smooth (hg x (ball_subset_closedBall hx)) a).continuousAt.comp_continuousWithinAt
      (f := Z) (hZ x hx)
  have hD : ContinuousOn (fun x => D J (Z x)) Disk := fun x hx =>
    ((hg x (ball_subset_closedBall hx)).fderiv_right (m := 2) (by decide)).continuousAt
      |>.comp_continuousWithinAt (f := Z) (hZ x hx)
  have hD₂ : ContinuousOn (fun x => D (D J) (Z x)) Disk := fun x hx =>
    (((hg x (ball_subset_closedBall hx)).fderiv_right (m := 2) (by decide)).fderiv_right
      (m := 1) (by decide)).continuousAt.comp_continuousWithinAt (f := Z) (hZ x hx)
  have hdual (i) : ContinuousOn (joDual X i) Disk := by
    intro x hx
    have h := ball_subset_closedBall hx
    exact ((jo_dual (hc x h) (hi x h) (fun j => ht x h (b j))).1 i).continuousAt.continuousWithinAt
  have htr : ContinuousOn (fun x => ∑ i, ⟪f x i,A x (f x i)⟫) Disk := by
    have hT (i) : ContinuousOn (fun x => D X x (b i)) Disk := fun x hx =>
      (((hc x (ball_subset_closedBall hx)).fderiv_right (m := 1) (by decide)).continuousAt
        |>.clm_apply continuousAt_const).continuousWithinAt
    have htr' : ContinuousOn (fun x => ∑ i, ⟪joDual X i x,A x (D X x (b i))⟫) Disk :=
      continuousOn_finsetSum _ fun i _ => (hdual i).inner (hA.clm_apply (hT i))
    refine htr'.congr fun x hx => ?_
    have h := ball_subset_closedBall hx
    have ht' (i) := ht x h (b i)
    obtain ⟨_,hy,hd⟩ := jo_dual (hc x h) (hi x h) ht'
    exact (jo_dual_shape (hn x h) ht' hy hd (hframe x hx).1 (hframe x hx).2
      (innerSL ℝ) (A x)).symm
  have hL (a) : ContinuousOn (fun x => tubeAffLower F a (Z x) (A x) (f x)) Disk :=
    ((hD.clm_apply continuousOn_const).mul htr).add
      ((hD₂.clm_apply continuousOn_const).clm_apply (hZ.snd.prodMk continuousOn_const))
  have hproj : ContinuousOn (fun x => svProj (N x)) Disk := by
    intro x hx
    let T : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
    have hm := hN x (ball_subset_closedBall hx)
    have hp : ContDiffAt ℝ 1 (fun y => svProj (N y)) x :=
      contDiffAt_const.sub ((T.contDiff.contDiffAt.comp x hm).smulRight hm)
    exact hp.continuousAt.continuousWithinAt
  have hc' (j x) (hx : x ∈ Disk) : ContDiffAt ℝ 1 (c j) x :=
    contDiffAt_const.inner ℝ (hY x hx)
  have hcoeff (j) : ContinuousOn (c j) Disk :=
    fun x hx => (hc' j x hx).continuousAt.continuousWithinAt
  have hgrad (j) : ContinuousOn (svGrad X (c j)) Disk := by
    have hd : ContinuousOn (D (c j)) Disk :=
      fun x hx => ((hc' j x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact continuousOn_finsetSum _ fun i _ =>
      (hd.clm_apply continuousOn_const).smul (hdual i)
  constructor
  · refine continuousOn_finsetSum _ fun j _ => ?_
    have hu : ContinuousOn (fun x => ⟪b₃ j,N x⟫) Disk := continuousOn_const.inner hZ.snd
    exact (hu.smul (hP.clm_apply (hgrad j))).sub
      ((hcoeff j).smul ((hC (b₃ j)).clm_comp hproj))
  · refine continuousOn_finsetSum _ fun j _ => ?_
    exact (((hP.clm_apply (hgrad j)).clm_apply (hA.clm_apply continuousOn_const)).add
      ((hC (b₃ j)).clm_apply (hgrad j))).sub ((hcoeff j).mul (hL (b₃ j)))

end RemovableSingularityLean.OneSidedCurvature
