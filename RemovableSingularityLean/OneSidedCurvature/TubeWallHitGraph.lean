/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallHitFlux
public import RemovableSingularityLean.OneSidedCurvature.TubeWallSystem
import Mathlib.Tactic.Positivity

/-!
# Interior boundary heights on a stationary graph

§4. Use the actual graph height in
the boundary comparison. On the open rank domain its gradient
agrees with that of the difference of the scalar graph functions.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_hit_graph (hW : planarFluxWeakHarnack) {l L R b δ : ℝ}
    (hl : 0 < l) (hL : 0 < L) (hR : 0 < R) (hb₀ : 0 < b) (hδ : 0 < δ) (M : ℝ) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ {F : E3 → E3 → ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    (_ : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (_ : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (_ : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (_ : ∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L)
    (_ : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n u u)
    (_ : ‖n‖ = 1) (_ : ∀ v, ⟪n,v⟫ = 0 ↔ ∃ z, i z = v)
    {S U : Set E3} {w : E3 → ℝ} {A D D₀ : Set Plane} {u : Plane → E3}
    (_ : IsOpen U) (_ : U ⊆ Ω) (_ : embedded_surface S) (_ : S ⊆ U)
    (_ : stationary F S U) (_ : stationary F {y ∈ U | graphHeight n w y = 0} U)
    (_ : ∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪n,y⟫ • n))
    (_ : ∀ y ∈ U, ‖fderiv ℝ w (y - ⟪n,y⟫ • n)‖ ≤ 1)
    (_ : ∀ y ∈ S, y + (-graphHeight n w y) • n ∈ U)
    (_ : IsOpen A)
    (_ : ∀ y ∈ A, u y ∈ S ∧ i.toContinuousLinearMap.adjoint (u y) = y ∧
      u '' A ∈ 𝓝[S] (u y) ∧ ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2)
    (_ : ∀ y ∈ S, 0 < graphHeight n w y)
    {ρ : ℝ} {x z : Plane},
    Convex ℝ D₀ → (∀ p ∈ D₀, closedBall p (5 * R) ⊆ D) →
    (∀ y ∈ frontier A ∩ D, ContinuousAt (graphHeight n w ∘ u) y) →
    ρ ∈ Ioc (0 : ℝ) ε → z ∈ D₀ → x ∈ A ∩ D₀ → dist z x ≤ M →
    Disjoint (ball z (ρ * b)) A →
    ∀ a : ℝ, (ρ ^ 4) ^ (-δ) * graphHeight n w (u x) < a →
      ∃ y ∈ frontier A ∩ D, graphHeight n w (u y) < a := by
  obtain ⟨ε,hε,hhit⟩ := tube_wall_hit_flux hW (show 0 < l / 3 ^ 3 by positivity)
    (show 0 < 3 * L by positivity) hR hb₀ hδ M
  refine ⟨ε,hε,?_⟩
  intro F n i hb hh hf hu hell hn hi S U w A D D₀ u ho hu' hs hsub hstat href hw hd hfoot
    hA hg hpos ρ x z hc hball hcont hρ hz hx hdist hmiss
  let a := fun y => ⟪n,u y⟫
  let v := fun y => w (i y)
  let G := fun j : Jet => F (i j.1 + j.2.1 • n) (n - i j.2.2)
  let X := wallFlux G a - wallFlux G v
  have h := tube_wall_system hl hL hb hh hf hu hell hn hi ho hu' hs hsub hstat href hw hd
    hfoot hA hg
  refine hhit (X := X) hc hball hA ?_ hcont hρ hz hx hdist hmiss
  intro y hy
  have heq : graphHeight n w ∘ u =ᶠ[𝓝 y] a - v := by
    filter_upwards [hA.mem_nhds hy] with z hz
    exact (h z hz).1.symm
  obtain ⟨_,hreg,hX,hrest⟩ := h y hy
  refine ⟨hpos _ (hg y hy).1,hreg.congr_of_eventuallyEq heq,hX,?_⟩
  rw [heq.gradient_eq,heq.eq_of_nhds]
  exact hrest


end RemovableSingularityLean.OneSidedCurvature
