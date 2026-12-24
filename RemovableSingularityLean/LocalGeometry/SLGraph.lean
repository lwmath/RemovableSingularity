/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLBound
public import RemovableSingularityLean.LocalGeometry.SLFlux
import RemovableSingularityLean.LocalGeometry.SLJet

/-!
# Graph estimates for arbitrary bounded slopes

§2. The equation may be given in divergence form or with
the two explicit coefficients of the graph density. The graph density is
denoted by G below, to keep L for the integrand derivative bound.
The unit disk is in rescaled graph coordinates. Take q = 0 and
t = 1 for the original chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1

/-- For classical solutions of either graph equation, a single constant
bounds the recentered Sobolev and Hölder norms on a smaller disk.
The slope cap is arbitrary and there is no bound on the input Hessian. -/
theorem graphbound_of_graph_equation {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    (M : ℝ) {r p γ : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      (∀ y ∈ ball 0 1, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ ball 0 1, ‖fderiv ℝ u y‖ ≤ M) →
      (∀ y ∈ ball 0 1, q + t • (i y + u y • n) ∈ Ω) →
      (let G := fun p : Plane × ℝ × Plane =>
         F (q + t • (i p.1 + p.2.1 • n)) (n - i p.2.2)
       let J := fun y => (y, u y, gradient u y)
       ∀ y ∈ ball 0 1,
         let H := fderiv ℝ (fderiv ℝ G) (J y)
         (∑ k, fderiv ℝ (fun z => fderiv ℝ G (J z) (0, 0, e k)) y (e k)) =
           fderiv ℝ G (J y) (0, 1, 0) ∨
         (∑ a, ∑ b, H (0, 0, e a) (0, 0, e b) * fderiv ℝ (fderiv ℝ u) y (e a) (e b)) =
           fderiv ℝ G (J y) (0, 1, 0) - (∑ k, H (e k, 0, 0) (0, 0, e k)) -
             H (0, 1, 0) (0, 0, gradient u y)) →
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
  obtain ⟨K, ν, hK, hν, hMK, hjet⟩ :=
    slope_graphbound_coefficients hl hL (show 0 < max M 1 from zero_lt_one.trans_le
      (le_max_right _ _))
  obtain ⟨C, hC, hb⟩ := graphbound_of_slope hν hK hr hr' hp hγ hγ'
  refine ⟨C, hC, ?_⟩
  intro F hh hf hu hell q n t i u ht ht' hn hi hc hd hpos heq
  have hd' := fun y hy => (hd y hy).trans (le_max_left M 1)
  obtain ⟨ha, he, hal, hsize, hfl⟩ :=
    hjet F hh hf hu hell q n t 1 i u ht ht' hn hi hc hd' hpos
  refine hb _ _ u hc (fun y hy => (hd' y hy).trans hMK) ha he hsize hal hfl ?_
  intro y hy
  rcases heq y hy with hdiv | hnon
  · exact (graphbound_density_equation hh hf hn hi (hc y hy) (hpos y hy)).mp hdiv
  · obtain ⟨hP, htr⟩ := graphbound_density_coefficients hh hf hn hi
      (y, u y, gradient u y) (hpos y hy)
    dsimp only at hP htr hnon
    simp only [hP, htr] at hnon
    exact hnon

end RemovableSingularityLean.LocalGeometry
