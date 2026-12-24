/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallDifference
import Mathlib.Tactic.Positivity

/-!
# Convergence of the two stationary graphs on smaller disks

§4. The comparison threshold is uniform over both surfaces
and over their centers and directions. The same two scalar functions
work for every interior radius, exponent and tolerance.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_convergence {l L t B r γ ε : ℝ} (hl : 0 < l) (hL : 0 < L)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hB : 0 < B) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
    ∀ {U S S₀ : Set E3} {n q : E3} {i : Plane →ₗᵢ[ℝ] E3}
      {u u₀ : Plane → ℝ} {τ : ℝ},
      IsOpen U → U ⊆ Ω → embedded_surface S → S ⊆ U → stationary F S U →
      embedded_surface S₀ → S₀ ⊆ U → stationary F S₀ U →
      ‖n‖ = 1 → (∀ w, ⟪n,i w⟫ = 0) →
      tubeWallUnit S q n t i u → tubeWallUnit S₀ q n t i u₀ →
      (∀ y ∈ ball 0 1, t * (u y - u₀ y) ∈ Ioc (0 : ℝ) (B * τ)) →
      τ ≤ δ → tubeWallSmall (u - u₀) r γ ε := by
  obtain ⟨R,hrR,hR⟩ := exists_between hr.2
  obtain ⟨α,hγα,hα⟩ := exists_between hγ.2
  obtain ⟨C,hC,hbound⟩ := tube_wall_interior hl hL (hr.1.trans hrR) hR (hγ.1.trans hγα) hα
  obtain ⟨a,ha,hdiff⟩ := tube_wall_difference hr.1 hrR hR hγ.1 hγα hC hε
  refine ⟨t * a / B,div_pos (mul_pos ht.1 ha) hB,?_⟩
  intro F hb hh hf hu hell U S S₀ n q i u u₀ τ ho hU hs hS hstat hs₀ hS₀ hstat₀ hn hi
    hunit hunit₀ hgap hτ
  have h := hbound F hb hh hf hu hell
  refine hdiff hunit.1 hunit₀.1 (h S hs U ho hU hS hstat q n t i u ht.1 ht.2 hn hi hunit)
    (h S₀ hs₀ U ho hU hS₀ hstat₀ q n t i u₀ ht.1 ht.2 hn hi hunit₀) ?_
  intro y hy
  obtain ⟨hy₀,hy₁⟩ := hgap y hy
  have hy' := pos_of_mul_pos_right hy₀ ht.1.le
  rw [abs_of_pos hy']
  exact (mul_le_mul_iff_right₀ ht.1).mp (hy₁.trans ((le_div_iff₀' hB).mp hτ))


end RemovableSingularityLean.OneSidedCurvature
