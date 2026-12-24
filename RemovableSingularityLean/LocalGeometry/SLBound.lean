/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBNorm
import RemovableSingularityLean.LocalGeometry.SLHessian
import RemovableSingularityLean.LocalGeometry.SLScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The interior estimates from the slope and quasilinear structure

§2. Use the planar argument to supply a Hessian bound
on an intermediate disk before applying the difference quotient
estimates. No Hessian norm or modulus occurs in the data. The
two-point assumptions will follow from the integrand bounds.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ


/-- Simultaneous interior Sobolev and Hölder bounds for the planar
equation. Both coefficient bounds are taken along the jet of u. -/
theorem graphbound_of_slope {ν K r p γ : ℝ} (hν : 0 < ν) (hK : 0 < K)
    (hr : 0 < r) (hr' : r < 1)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Plane → Mat) (f u : Plane → ℝ),
      (∀ x ∈ ball (0 : Plane) 1, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ ball (0 : Plane) 1, ‖fderiv ℝ u x‖ ≤ K) →
      (∀ x ∈ ball (0 : Plane) 1, ∀ i j, A x i j = A x j i ∧ |A x i j| ≤ K) →
      (∀ x ∈ ball (0 : Plane) 1, ∀ v : Plane,
        ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * v i * v j) →
      (∀ x ∈ ball (0 : Plane) 1, |f x| ≤ K) →
      (∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1, ∀ i j,
        |A x i j - A y i j| ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) →
      (∀ x ∈ ball (0 : Plane) 1, ∀ y ∈ ball (0 : Plane) 1,
        |f x - f y| ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) →
      (∀ x ∈ ball (0 : Plane) 1,
        (∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) = f x) →
      let B := ball (0 : Plane) r
      let μ := volume.restrict B
      let q := ENNReal.ofReal p
      let U := fun x => u x - u 0
      let P := fun j x => fderiv ℝ u x (e j)
      let H := fun i j x => fderiv ℝ (fderiv ℝ u) x (e i) (e j)
      let T := fderiv ℝ (fderiv ℝ u)
      ∃ g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ,
        MemLp U q μ ∧ (∀ i j k, MemLp (P j) q μ ∧ MemLp (H i j) q μ ∧ MemLp (g i j k) q μ) ∧
        (∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∀ i j k, (∫ x in B, P j x * φ x) = -(∫ x in B, U x * fderiv ℝ φ x (e j)) ∧
            (∫ x in B, H i j x * φ x) = -(∫ x in B, P j x * fderiv ℝ φ x (e i)) ∧
            (∫ x in B, g i j k x * φ x) = -(∫ x in B, H i j x * fderiv ℝ φ x (e k))) ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ C * dist x y ^ γ) ∧
        lpNorm U q μ + (∑ j, lpNorm (P j) q μ) + (∑ i, ∑ j, lpNorm (H i j) q μ) +
          (∑ i, ∑ j, ∑ k, lpNorm (g i j k) q μ) +
          (⨆ x : B, |U x|) + (⨆ x : B, ‖fderiv ℝ u x‖) + (⨆ x : B, ‖T x‖) +
          (⨆ x : B, ⨆ y : B, ‖T x - T y‖ / dist (x : Plane) y ^ γ) ≤ C := by
  obtain ⟨s, hrs, hs⟩ := exists_between hr'
  obtain ⟨H, hH, hbound⟩ := slope_hessian hs hν hK
  let L := K * (1 + H) + H
  have hL : 0 < L := by unfold L; positivity
  have hKL : K ≤ L := by unfold L; nlinarith
  have hHL : H ≤ L := by unfold L; nlinarith
  have hKL' : K * (1 + H) ≤ L := le_add_of_nonneg_right hH.le
  obtain ⟨C, hC, hlin⟩ := graphbound_linear_estimates hr hrs hν hL hp hγ hγ'
  refine ⟨19 * C, by positivity, ?_⟩
  intro A f u hc hd ha he hf hal hfl heq
  have hh := hbound A f u hc hd ha he hf hal hfl heq
  have sub : ball (0 : Plane) s ⊆ ball 0 1 := ball_subset_ball hs.le
  have hcs := fun x hx => hc x (sub hx)
  have hLip {x y : Plane} (hx : x ∈ ball (0 : Plane) s) (hy : y ∈ ball (0 : Plane) s)
      {b : ℝ} (hb : b ≤ K * (dist x y + ‖fderiv ℝ u x - fderiv ℝ u y‖)) :
      b ≤ L * dist x y :=
    (slope_lipschitz hK hcs hh hx hy hb).trans (mul_le_mul_of_nonneg_right hKL' dist_nonneg)
  exact graphbound_sum hr hC hγ (hlin A f u hcs
    (fun x hx => (hd x (sub hx)).trans hKL)
    (fun x hx => (hh x hx).trans hHL)
    (fun x hx i j => (ha x (sub hx) i j).imp_right (fun h => h.trans hKL))
    (fun x hx => he x (sub hx))
    (fun x hx y hy i j => hLip hx hy (hal x (sub hx) y (sub hy) i j))
    (fun x hx y hy => hLip hx hy (hfl x (sub hx) y (sub hy)))
    (fun x hx => heq x (sub hx)))

end RemovableSingularityLean.LocalGeometry
