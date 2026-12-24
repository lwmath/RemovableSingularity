/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLFlux

/-!
# Classical graph solutions in the common frame

The input for §2 allows either equation from §2 at
each base point. Both equations give the same ambient contraction.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

/-- Unit disk graph in the rescaled chart of §2. -/
@[expose] def dt_solution (F : E3 → E3 → ℝ) (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3)
    (M : ℝ) (u : Plane → ℝ) : Prop :=
  (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 u y) ∧
  (∀ y ∈ ball 0 1, ‖D u y‖ ≤ M) ∧
  (∀ y ∈ ball 0 1, q + t • (i y + u y • n) ∈ Ω) ∧
  (let G := fun p : Plane × ℝ × Plane =>
     F (q + t • (i p.1 + p.2.1 • n)) (n - i p.2.2)
   let J := fun y => (y, u y, gradient u y)
   ∀ y ∈ ball 0 1,
     let H := D (D G) (J y)
     (∑ k, D (fun z => D G (J z) (0, 0, e k)) y (e k)) =
       D G (J y) (0, 1, 0) ∨
     (∑ a, ∑ b, H (0, 0, e a) (0, 0, e b) * D (D u) y (e a) (e b)) =
       D G (J y) (0, 1, 0) - (∑ k, H (e k, 0, 0) (0, 0, e k)) -
         H (0, 1, 0) (0, 0, gradient u y))

theorem dt_equation {F : E3 → E3 → ℝ}
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    {q n : E3} {t M : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (hu : dt_solution F q n t i M u) :
    let Z := fun y => (q + t • (i y + u y • n), n - i (gradient u y))
    let P := fun y => D (D (F (Z y).1)) (Z y).2
    ∀ y ∈ ball 0 1,
      (∑ a, ∑ b, P y (i (e a)) (i (e b)) * D (D u) y (e a) (e b)) =
        t * mixedNormalTrace F (Z y).1 (Z y).2 := by
  intro Z P y hy
  rcases hu.2.2.2 y hy with hdiv | hnon
  · exact (graphbound_density_equation hh hf hn hi (hu.1 y hy) (hu.2.2.1 y hy)).mp hdiv
  · obtain ⟨hP, htr⟩ := graphbound_density_coefficients hh hf hn hi
      (y, u y, gradient u y) (hu.2.2.1 y hy)
    dsimp only at hP htr hnon
    simp only [hP, htr] at hnon
    exact hnon

end RemovableSingularityLean.LocalGeometry
