/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBNorm
public import RemovableSingularityLean.LocalGeometry.GBStationary
import RemovableSingularityLean.LocalGeometry.GBJet
import RemovableSingularityLean.LocalGeometry.GBJetUniform
import Mathlib.Tactic.Positivity

/-!
# Interior regularity on the rescaled stationary graph

§2 in the graph estimate. Here the geometric Hessian bound is
already available, so the proof starts at the nondivergence equation.
The estimates apply in units of the original intrinsic ball radius.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1

/-- On the interior chart the same constant works for every integrand
with the given bounds, stationary surface, center, frame and scale. The Sobolev sum
contains all ordered components through order three. The Hölder terms
use operator norms of the first and second derivatives. -/
theorem graphbound_stationary_interior {l L : ℝ}
    (hl : 0 < l) (hL : 0 < L)
    {r R H p γ : ℝ} (hr : 0 < r) (hrR : r < R) (hH : 0 ≤ H)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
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
    ∀ (S : Set E3), embedded_surface S → stationary F S (Ω \ {0}) →
    ∀ (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      (∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y) →
      (∀ y ∈ ball 0 R, ‖fderiv ℝ u y‖ ≤ 4 / 3) →
      (∀ y ∈ ball 0 R, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ H) →
      (∀ y ∈ ball 0 R, ‖q + t • (i y + u y • n)‖ ≤ 1 / 2) →
      (let g := fun y => q + t • (i y + u y • n)
       ∀ y ∈ ball 0 R, g y ∈ S ∧ g '' ball 0 R ∈ 𝓝[S] (g y)) →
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
  have hK : 0 < (1 + 200 * L) * (3 + H) := by positivity
  have hν : 0 < l / 48 := by positivity
  obtain ⟨C,hC,hlin⟩ := graphbound_linear_estimates hr hrR hν hK hp hγ hγ'
  refine ⟨19*C,by positivity,?_⟩
  intro F hb hh hf hu hell S hs hst q n t i u ht ht' hn hi hc hd hb' hpos hS
  obtain ⟨hM, hsize, hlips⟩ := graphbound_uniform_coefficients hL hh hf hu
  obtain ⟨hslope, hhess, hG⟩ := graphbound_coefficients hl hH hM hh hf hsize hlips hell
  obtain ⟨ha, he, hlip, _, hf'⟩ := hG q n t R i u ht ht' hn hi hc hd hb' hpos
  have heq := graphbound_equation hl hb hh hf hs hst ht hn hi hc hpos hS
  exact graphbound_sum hr hC hγ (hlin _ _ u hc (fun y hy => (hd y hy).trans hslope)
    (fun y hy => (hb' y hy).trans hhess) ha he hlip hf' heq)

end RemovableSingularityLean.LocalGeometry
