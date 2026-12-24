/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAffLevel
public import RemovableSingularityLean.OneSidedCurvature.TubeAffCurvature
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Jacobi chart data from a stationary level set

§4. Use the actual derivative of the level normal
and its extension by zero in the normal direction. The supplied
frame need only be orthonormal and tangent at each point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Shape" => E3 →L[ℝ] E3
local notation "Args" => (E3 × ℝ) × (E3 × Shape)
local notation "Data" => Args × (E3 × E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "B" => ball (0 : E3) 1
variable {F : E3 → E3 → ℝ}

open Filter Topology
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
open MeasureTheory

theorem tube_aff_data {r : ℝ} {g : E3 → ℝ} {X : Plane → E3} {f : Plane → Fin 2 → E3}
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ x ∈ B, ∀ n, n ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hx : ∀ x ∈ Cl r, X x ∈ B)
    (hc : ∀ x ∈ Cl r, ContDiffAt ℝ 2 X x)
    (hg : ∀ x ∈ Cl r, ContDiffAt ℝ 2 g (X x) ∧ gradient g (X x) ≠ 0)
    (hz : ∀ x ∈ Cl r, ∀ᶠ y in 𝓝 x, g (X y) = 0)
    (hdiv : ∀ x ∈ Disk r, ambientDiv (cahnHoffman F (leafNormal g)) (X x) = 0)
    (hfr : ∀ x ∈ Disk r, Orthonormal ℝ (f x) ∧ ∀ i, ⟪leafNormal g (X x),f x i⟫ = 0) :
    let N := leafNormal g ∘ X
    let A := fun y => (D (leafNormal g) (X y)).comp (svProj (N y))
    (∀ x ∈ Cl r, ContDiffAt ℝ 1 N x) ∧
    (∀ x ∈ Cl r, ‖N x‖ = 1) ∧
    (∀ x ∈ Cl r, ∀ v, ⟪N x,D X x v⟫ = 0) ∧
    (∀ x ∈ Cl r, ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x)) ∧
    (∀ x ∈ Disk r, ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) ∧
    (∀ x ∈ Disk r, (∀ i, A x (D X x (b i)) = D N x (b i)) ∧
      (∀ v w, ⟪A x v,w⟫ = ⟪v,A x w⟫) ∧ A x (N x) = 0 ∧ Orthonormal ℝ (f x) ∧
      (∀ i, ⟪N x,f x i⟫ = 0) ∧ joCurvature F (X x,N x) (f x) (fun i => A x (f x i)) = 0) ∧
    ContinuousOn A (Disk r) := by
  intro N A
  have H (x) (h : x ∈ Cl r) :=
    tube_aff_level (hc x h) (hg x h).1 (hg x h).2 (hz x h)
  have hF (x) (h : x ∈ Cl r) : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x) :=
    hf _ (hx x h) _ (norm_ne_zero_iff.mp ((H x h).2.1.trans_ne one_ne_zero))
  refine ⟨fun x h => (H x h).1,fun x h => (H x h).2.1,fun x h => (H x h).2.2.1,hF,
    fun x h => (isOpen_ball.eventually_mem (hx x (ball_subset_closedBall h))).mono hh,?_,
    fun x h => (H x (ball_subset_closedBall h)).2.2.2.1.continuousWithinAt⟩
  intro x h
  have h' := ball_subset_closedBall h
  obtain ⟨_,hn,_,_,ha,hs,hnA⟩ := H x h'
  obtain ⟨ho,ht⟩ := hfr x h
  exact ⟨ha,hs,hnA,ho,ht,tube_aff_curvature (hF x h') (hh _ (hx x h'))
    (tube_shape_formula (hg x h').1 (hg x h').2).1 hn ho ht (hdiv x h)⟩

end RemovableSingularityLean.OneSidedCurvature
