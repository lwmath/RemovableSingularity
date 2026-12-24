/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLScale
public import RemovableSingularityLean.LocalGeometry.GBWeakGraph
import RemovableSingularityLean.LocalGeometry.SLEnergy
import RemovableSingularityLean.LocalGeometry.SLMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exclusion of normalized solutions on large disks

The order of choices matters. Obtain a uniform modulus on a fixed
disk first, then choose the outer radius and the error tolerance using
the small-energy lemma. No regularity of a limiting equation is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ


/-- The rescaled solutions that would witness unbounded interior
Hessians cannot have unit Hessian norm at the origin. -/
theorem slope_obstruction {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ R δ : ℝ, 1 < R ∧ 0 < δ ∧ ∀ (A : Plane → Mat) (f u : Plane → ℝ),
      (∀ x ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ ball (0 : Plane) R, ‖fderiv ℝ u x‖ ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 2) →
      (∀ x ∈ ball (0 : Plane) R, ∀ i j, A x i j = A x j i ∧ |A x i j| ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ v : Plane,
        ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * v i * v j) →
      (∀ x ∈ ball (0 : Plane) R, |f x| ≤ δ) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R, ∀ i j,
        |A x i j - A y i j| ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R,
        |f x - f y| ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) →
      (∀ x ∈ ball (0 : Plane) R,
        (∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) = f x) →
      ‖fderiv ℝ (fderiv ℝ u) 0‖ ≠ 1 := by
  let L := K * (1 + 2) + 2
  have hL : 0 < L := by unfold L; positivity
  have hKL : K ≤ L := by unfold L; linarith
  have hHL : 2 ≤ L := by unfold L; linarith
  have hKL' : K * (1 + 2) ≤ L := by unfold L; linarith
  obtain ⟨C, _, hlin⟩ := graphbound_linear_interior (r := 1/2) (R := 1)
    (γ := 1/2) (p := 2) (by norm_num) (by norm_num) hν hL
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ε, hε, hmass⟩ := slope_mass C
  obtain ⟨R, δ, hR, hδ, hsmall⟩ := slope_small_energy hν hK (half_pos hε)
  refine ⟨R, δ, hR, hδ, ?_⟩
  intro A f u hc hd hh ha he hf hal hfl heq h0
  have sub : ball (0 : Plane) 1 ⊆ ball 0 R := ball_subset_ball hR.le
  have hLip {x y : Plane} (hx : x ∈ ball (0 : Plane) 1) (hy : y ∈ ball (0 : Plane) 1)
      {b : ℝ} (hb : b ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) :
      b ≤ L * dist x y :=
    (slope_lipschitz hK hc hh (sub hx) (sub hy) hb).trans
      (mul_le_mul_of_nonneg_right hKL' dist_nonneg)
  have hhold := (hlin A f u (fun x hx => hc x (sub hx))
    (fun x hx => (hh x (sub hx)).trans hHL)
    (fun x hx i j => (ha x (sub hx) i j).imp_right (fun h => h.trans hKL))
    (fun x hx => he x (sub hx))
    (fun x hx y hy i j => hLip hx hy (hal x (sub hx) y (sub hy) i j))
    (fun x hx y hy => hLip hx hy (hfl x (sub hx) y (sub hy)))
    (fun x hx => heq x (sub hx))).1
  obtain ⟨i, j, hij⟩ := hmass R u hR hc h0 hhold
  have hs := hsmall A u hc hd (fun x hx i j => (ha x hx i j).2) he
    (fun x hx => by rw [heq x hx]; exact hf x hx) i j
  exact (not_le_of_gt (half_lt_self hε)) (hij.trans hs)

end RemovableSingularityLean.LocalGeometry
