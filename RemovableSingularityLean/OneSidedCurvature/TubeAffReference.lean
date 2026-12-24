/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffMoving
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Reference divergence for the three projected components

§4. On the reference surface the projected normal
is identically zero. Its equation therefore gives the weak
divergence of the reference flux, with the original area factor.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "ρ" => joArea X

open MeasureTheory
variable {A : Plane → E3 →L[ℝ] E3} {f : Plane → Fin 2 → E3} {r : ℝ}
local notation "Disk" => ball (0 : Plane) r
local notation "K" => closedBall (0 : Plane) r

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_aff_projection_smooth {m : Plane → E3} (hm : ContDiffAt ℝ 1 m x) (a : E3) :
    ContDiffAt ℝ 1 (fun y => svProj (m y) a) x :=
  contDiffAt_const.sub ((hm.inner ℝ contDiffAt_const).smul hm)

theorem tube_aff_reference
    (hc : ∀ x ∈ K, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ K, Function.Injective (D X x))
    (hN : ∀ x ∈ K, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ K, ‖N x‖ = 1)
    (ht : ∀ x ∈ K, ∀ v, ⟪N x, D X x v⟫ = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ x ∈ Disk, ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hshape : ∀ x ∈ Disk, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x, f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0)
    (a : E3) (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) (htu : tsupport u ⊆ Disk) :
    let c := fun j y => ⟪b₃ j,svProj (N y) a⟫
    let W := fun x => ∑ j, tubeAffZ F (Z x) (b₃ j) (c j x) (svGrad X (c j) x)
    let g := fun x => ∑ j, tubeAffG F (Z x) (A x) (f x) (b₃ j) (c j x) (svGrad X (c j) x)
    let R := fun x => ρ x * (W x (svGrad X u x) - g x * u x)
    IntegrableOn R Disk ∧ (∫ x in Disk, R x) = 0 := by
  intro c W g R
  let Y := fun y => svProj (N y) a
  let v := fun y => ⟪Y y,N y⟫
  let H := fun x => ρ x * (joP F (Z x) (svGrad X v x) (svGrad X u x) -
      joQ F (Z x) (f x) (fun i => A x (f x i)) * v x * u x - W x (svGrad X u x) + g x * u x)
  have he : IntegrableOn H Disk ∧ (∫ x in Disk, H x) = 0 :=
    tube_aff_moving hc hi hN hn ht hg hh hshape
      (fun x hx => tube_aff_projection_smooth (hN x (ball_subset_closedBall hx)) a) hu hcu htu
  have heq : EqOn (fun x => -H x) R Disk := by
    intro x hx
    have hv : v =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (real_inner_comm _ _).trans (tube_proj_tangent (hn y (ball_subset_closedBall hy)) a)
    have hgrad : svGrad X v x = 0 := by
      simp only [svGrad,hv.fderiv_eq,fderiv_fun_const,Pi.zero_apply,zero_apply,zero_smul,Finset.sum_const_zero]
    dsimp only [H,R]
    rw [hgrad,hv.self_of_nhds,map_zero,zero_apply]
    ring
  refine ⟨he.1.neg.congr_fun heq measurableSet_ball,
    Eq.trans (setIntegral_congr_fun measurableSet_ball heq.symm) ?_⟩
  rw [integral_neg,he.2,neg_zero]

end RemovableSingularityLean.OneSidedCurvature
