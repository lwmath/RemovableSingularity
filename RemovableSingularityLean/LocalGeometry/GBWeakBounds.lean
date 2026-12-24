/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeak
public import RemovableSingularityLean.LocalGeometry.GBWeakEquation
import RemovableSingularityLean.LocalGeometry.GBWeakLower
import RemovableSingularityLean.LocalGeometry.GBWeakGraph

/-!
# Scaled graph bounds, given the slope and Hessian control

§2. On any smaller concentric disk a single constant
bounds the recentered height, the classical first two derivatives,
the Hölder seminorm of the Hessian, and all coordinate Lᵖ norms
through order three. The three weak derivative identities use
the same intermediate functions.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology MeasureTheory Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Interior estimates for C² graphs solving a uniformly elliptic
equation with Lipschitz coefficients and right side. The bound on
the classical Hessian is supplied geometrically at §2. -/
theorem graphbound_linear_estimates {r R ν K p γ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hν : 0 < ν) (hK : 0 < K) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Plane → Mat) (f u : Plane → ℝ),
      (∀ x ∈ ball (0 : Plane) R, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ ball (0 : Plane) R, ‖fderiv ℝ u x‖ ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ i j, A x i j = A x j i ∧ |A x i j| ≤ K) →
      (∀ x ∈ ball (0 : Plane) R, ∀ v : Plane,
        ν * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * v i * v j) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R, ∀ i j,
        |A x i j - A y i j| ≤ K * dist x y) →
      (∀ x ∈ ball (0 : Plane) R, ∀ y ∈ ball (0 : Plane) R,
        |f x - f y| ≤ K * dist x y) →
      (∀ x ∈ ball (0 : Plane) R,
        (∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) = f x) →
      let B := ball (0 : Plane) r
      let μ := volume.restrict B
      let q := ENNReal.ofReal p
      let U := fun x => u x - u 0
      (∀ x ∈ B, |U x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C) ∧
      (∀ x ∈ B, ∀ y ∈ B, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        C * dist x y ^ γ) ∧
      MemLp U q μ ∧ lpNorm U q μ ≤ C ∧
      ∀ i j k : Fin 2,
        let P := fun x => fderiv ℝ u x (e j)
        let H := fun x => fderiv ℝ (fderiv ℝ u) x (e i) (e j)
        MemLp P q μ ∧ lpNorm P q μ ≤ C ∧ MemLp H q μ ∧ lpNorm H q μ ≤ C ∧
        ∃ g : Plane → ℝ, MemLp g q μ ∧ lpNorm g q μ ≤ C ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
          (∫ x in B, P x * φ x) = -(∫ x in B, U x * fderiv ℝ φ x (e j)) ∧
          (∫ x in B, H x * φ x) = -(∫ x in B, P x * fderiv ℝ φ x (e i)) ∧
          (∫ x in B, g x * φ x) = -(∫ x in B, H x * fderiv ℝ φ x (e k)) := by
  obtain ⟨C, hc, hC⟩ := graphbound_linear_interior hr hrR hν hK hp hγ hγ'
  obtain ⟨D, _, hD⟩ := graphbound_lower hr hK (zero_lt_one.trans hp)
  have hc' : C ≤ max C D := le_max_left _ _
  have hd' : D ≤ max C D := le_max_right _ _
  refine ⟨max C D, hc.trans hc', ?_⟩
  intro A f u hu hs hb hsym hell hA hf he
  obtain ⟨hh, hw⟩ := hC A f u hu hb hsym hell hA hf he
  have hsub : ball (0 : Plane) r ⊆ ball 0 R := ball_subset_ball hrR.le
  obtain ⟨hl, hm, hU, hL⟩ := hD u (fun x hx => hu x (hsub hx))
    (fun x hx => hs x (hsub hx)) (fun x hx => hb x (hsub hx))
  refine ⟨?_, ?_, hm, hU.trans hd', ?_⟩
  · intro x hx
    obtain ⟨h₀, h₁, h₂⟩ := hl x hx
    exact ⟨h₀.trans hd', h₁.trans hd', h₂.trans hd'⟩
  · intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  · intro i j k
    obtain ⟨hP, hP', hH, hH', ht⟩ := hL i j
    obtain ⟨g, hg, hg', hw'⟩ := hw i j k
    refine ⟨hP, hP'.trans hd', hH, hH'.trans hd', g, hg, hg'.trans hc', ?_⟩
    intro φ hφ hc hs
    exact ⟨(ht φ hφ hc hs).1, (ht φ hφ hc hs).2, hw' φ hφ hc hs⟩

end RemovableSingularityLean.LocalGeometry
