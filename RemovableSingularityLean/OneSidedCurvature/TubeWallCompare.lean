/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallHarnack
public import RemovableSingularityLean.OneSidedCurvature.TubeWallSystem
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Interior comparison of heights above the stationary graph

§4. The comparison constant precedes both graphs and the
radius. Use HN-D2 v1 on the difference of the two actual fluxes.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_compare (hH : planarFluxHarnack) {l L : ℝ} (hl : 0 < l) (hL : 0 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : E3 → E3 → ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    (_ : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (_ : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (_ : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (_ : ∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L)
    (_ : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n u u)
    (_ : ‖n‖ = 1) (_ : ∀ v, ⟪n,v⟫ = 0 ↔ ∃ z, i z = v)
    {S U : Set E3} {w : E3 → ℝ} {D : Set Plane} {u : Plane → E3}
    (_ : IsOpen U) (_ : U ⊆ Ω) (_ : embedded_surface S) (_ : S ⊆ U)
    (_ : stationary F S U) (_ : stationary F {y ∈ U | graphHeight n w y = 0} U)
    (_ : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪n,y⟫ • n))
    (_ : ∀ y ∈ U, ‖fderiv ℝ w (y - ⟪n,y⟫ • n)‖ ≤ 1)
    (_ : ∀ y ∈ S, y + (-graphHeight n w y) • n ∈ U)
    (_ : IsOpen D)
    (_ : ∀ y ∈ D, u y ∈ S ∧ i.toContinuousLinearMap.adjoint (u y) = y ∧
      u '' D ∈ 𝓝[S] (u y) ∧ ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2)
    (_ : ∀ y ∈ S, 0 < graphHeight n w y)
    {p : Plane} {r : ℝ}, r ∈ Ioc (0 : ℝ) 1 → closedBall p (4 * r) ⊆ D →
    ∀ y ∈ ball p r, graphHeight n w (u y) ≤ C * graphHeight n w (u p) ∧
      graphHeight n w (u p) ≤ C * graphHeight n w (u y) := by
  obtain ⟨C,hC,hbound⟩ := hH (l / 3 ^ 3) (3 * L) (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro F n i hb hh hf hu hell hn hi S U w D u ho hu' hs hsub hstat href hw hd hfoot
    hD hg hpos p r hr hball y hy
  let a := fun y => ⟪n,u y⟫
  let b := fun y => w (i y)
  let g := a - b
  let G := fun j : Jet => F (i j.1 + j.2.1 • n) (n - i j.2.2)
  let X := wallFlux G a - wallFlux G b
  have h := tube_wall_system hl hL hb hh hf hu hell hn hi ho hu' hs hsub hstat href hw hd
    hfoot hD hg
  have hsmall : ball p r ⊆ D := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [hr.1]))).trans hball
  rw [← (h y (hsmall hy)).1,← (h p (hsmall (mem_ball_self hr.1))).1]
  refine hbound p r g X hr ?_ y hy
  intro z hz
  have hz' := hball hz
  refine ⟨?_,(h z hz').2⟩
  exact (hpos (u z) (hg z hz').1).trans_eq (h z hz').1.symm


end RemovableSingularityLean.OneSidedCurvature
