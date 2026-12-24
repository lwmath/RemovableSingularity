/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffProduct
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The weak equation for a moving ambient component

§4. Sum the three translation equations with the
coefficients of the actual C¹ field. Keep the two fluxes and
their scalar sources separate for the reference comparison.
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

theorem tube_aff_moving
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
    {Y : Plane → E3} (hY : ∀ x ∈ Disk, ContDiffAt ℝ 1 Y x)
    (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) (htu : tsupport u ⊆ Disk) :
    let v := fun y => ⟪Y y,N y⟫
    let c := fun j y => ⟪b₃ j,Y y⟫
    let W := fun x => ∑ j, tubeAffZ F (Z x) (b₃ j) (c j x) (svGrad X (c j) x)
    let g := fun x => ∑ j, tubeAffG F (Z x) (A x) (f x) (b₃ j) (c j x) (svGrad X (c j) x)
    let R := fun x => ρ x * (joP F (Z x) (svGrad X v x) (svGrad X u x) -
      joQ F (Z x) (f x) (fun i => A x (f x i)) * v x * u x - W x (svGrad X u x) + g x * u x)
    IntegrableOn R Disk ∧ (∫ x in Disk, R x) = 0 := by
  intro v c W g R
  let w := fun j => c j * (fun y => ⟪b₃ j,N y⟫)
  let L := fun j x => ρ x * (joP F (Z x) (svGrad X (w j) x) (svGrad X u x) -
      joQ F (Z x) (f x) (fun i => A x (f x i)) * w j x * u x -
      tubeAffZ F (Z x) (b₃ j) (c j x) (svGrad X (c j) x) (svGrad X u x) +
      tubeAffG F (Z x) (A x) (f x) (b₃ j) (c j x) (svGrad X (c j) x) * u x)
  have hc' (j x) (hx : x ∈ Disk) : ContDiffAt ℝ 1 (c j) x :=
    contDiffAt_const.inner ℝ (hY x hx)
  have hL (j) : IntegrableOn (L j) Disk ∧ (∫ x in Disk, L j x) = 0 :=
    tube_aff_product hc hi hN hn ht hg hh hshape (b₃ j) (hc' j) hu hcu htu
  have he : v = fun y => ∑ j, w j y := by
    funext y
    unfold v
    conv => lhs; arg 2; rw [← (b₃).sum_repr' (Y y)]
    simp only [sum_inner,real_inner_smul_left,w,c,Pi.mul_apply]
  have hgrad (x) (hx : x ∈ Disk) : svGrad X v x = ∑ j, svGrad X (w j) x := by
    have hd (j) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (w j) x :=
      ((hc' j x hx).mul (contDiffAt_const.inner ℝ (hN x (ball_subset_closedBall hx)))).differentiableAt
        one_ne_zero
    simp only [he,svGrad,fderiv_fun_sum hd,sum_apply,Finset.sum_smul]
    rw [Finset.sum_comm]
  have heq : EqOn (fun x => ∑ j, L j x) R Disk := by
    intro x hx
    dsimp only [R,W,g,L]
    rw [hgrad x hx,congrFun he x]
    simp only [map_sum,sum_apply,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,mul_add,mul_sub]
  have hi' : IntegrableOn (fun x => ∑ j, L j x) Disk :=
    integrable_finsetSum _ (fun j _ => (hL j).1)
  refine ⟨hi'.congr_fun heq measurableSet_ball,
    Eq.trans (setIntegral_congr_fun measurableSet_ball heq.symm) ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hL j).1)]
  simp only [fun j => (hL j).2,Finset.sum_const_zero]

end RemovableSingularityLean.OneSidedCurvature
