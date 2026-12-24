/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.LocalGeometry.SVPairField
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The relative Hessian in patch coordinates

§2. Differentiate the tangential gradient along the patch,
then project the result onto the tangent plane. The value in a tangent
direction does not depend on the representative of the relative
differential or on the chosen coordinates.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {M : Set E3} {N : E3 → E3} {x : Plane} {u : E3 → ℝ}

private theorem sv_patch_grad_smooth (p : SVPatch M N) (hx : x ∈ ball 0 p.r)
    (hu : ContDiff ℝ 2 u) : ContDiffAt ℝ 1 (svGrad p.X (u ∘ p.X)) x := by
  have h := ball_subset_closedBall hx
  have hc : ContDiffAt ℝ 2 (u ∘ p.X) x := hu.contDiffAt.comp x (p.hc x h)
  have ht i := p.ht x h (b i)
  have hd := (jo_dual (p.hc x h) (p.hi x h) ht).1
  have hi (i) : ContDiffAt ℝ 1 (fun z => D (u ∘ p.X) z (b i) • joDual p.X i z) x :=
    ((hc.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).smul (hd i)
  unfold svGrad
  simp only [Fin.sum_univ_two]
  exact (hi 0).add (hi 1)

/-- The projected relative derivative of the tangential gradient is
the covariant Hessian computed in any oriented surface patch. -/
theorem sv_hessian (p : SVPatch M N) (hx : x ∈ ball 0 p.r) (hu : ContDiff ℝ 2 u)
    {v : E3} (hv : ⟪N (p.X x), v⟫ = 0) :
    svProj (N (p.X x))
      (fderivWithin ℝ (fun y => gapTangentialGradient M (N y) u y) M (p.X x) v) =
    svHess p.X (N ∘ p.X) (u ∘ p.X) x v := by
  let G := fun y => gapTangentialGradient M (N y) u y
  let g := svGrad p.X (u ∘ p.X)
  have h := ball_subset_closedBall hx
  have he (z) (hz : z ∈ ball 0 p.r) : G (p.X z) = g z := by
    have hu' : ContDiffAt ℝ 2 (u ∘ p.X) z :=
      hu.contDiffAt.comp z (p.hc z (ball_subset_closedBall hz))
    exact congrArg Prod.snd (sv_jet_chart p hz (hu'.differentiableAt (by decide)))
  have hcov : p.X '' ball 0 p.r ∈ 𝓝[M] (p.X x) := by
    rw [← p.hiso]
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (p.ho.mem_nhds (sv_patch_mem p hx).2))
  have hd : DifferentiableWithinAt ℝ G M (p.X x) := by
    have hg : DifferentiableAt ℝ g (p.Q (p.X x)) := by
      rw [p.hinv x h]
      exact (sv_patch_grad_smooth p hx hu).differentiableAt one_ne_zero
    refine (hg.comp _ (p.hQ.differentiable one_ne_zero _)).differentiableWithinAt
      |>.congr_of_eventuallyEq_of_mem ?_ (sv_patch_mem p hx).1
    filter_upwards [hcov] with z hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [Function.comp_apply, p.hinv t (ball_subset_closedBall ht), he t ht]
  have hD := hd.hasFDerivWithinAt.comp_hasFDerivAt x
    ((p.hc x h).differentiableAt (by decide)).hasFDerivAt
    ((isOpen_ball.eventually_mem hx).mono fun _ hz => (sv_patch_mem p hz).1)
  have heq : G ∘ p.X =ᶠ[𝓝 x] g := (isOpen_ball.eventually_mem hx).mono he
  have ht := (sv_lift_tangent (N := N ∘ p.X) (A := svShape M N (p.X x))
    (p.hc x h) (p.hi x h) (p.hn x h) (fun i => p.ht x h (b i))
    (fun i => sv_shape_chart p hx (b i)) hv).1
  have hval : D g x (svLift p.X x v) = fderivWithin ℝ G M (p.X x) v := by
    rw [← heq.fderiv_eq, hD.fderiv, ContinuousLinearMap.comp_apply, ht]
  change svProj (N (p.X x)) (fderivWithin ℝ G M (p.X x) v) = _
  rw [← hval]
  rfl

end RemovableSingularityLean.LocalGeometry
