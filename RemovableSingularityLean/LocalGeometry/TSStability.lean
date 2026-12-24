/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSTwoSided
public import RemovableSingularityLean.LocalGeometry.SVCompact

/-!
# Compact Lipschitz stability without a prescribed orientation

§2. Select a normal on the properly embedded
surface before the integrand, bounds, frame or test. The differential
bounds below only involve this unit normal. Properness identifies the
punctured-ball integration domain with the surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open RemovalCriteria MeasureTheory

local notation "D" => fderiv ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "U" => (Ω \ {0} : Set E3)
local notation "μ" => surfaceMeasure E3

/-- A single normal field for the Jacobi form and the curvature estimate. -/
theorem ts_stability {S : Set E3} (hs : embedded_surface S) (hp : proper_in S U) :
    ∃ N : E3 → E3, ContDiffOn ℝ 1 N S ∧ ContinuousOn N S ∧
      (∀ y ∈ S, euclideanUnitNormal S y (N y)) ∧
      ∀ (F : E3 → E3 → ℝ) (l L : ℝ), 0 < l →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      stationary F S U → stable F S U → 0 ≤ L →
      (∀ y ∈ S, ‖D (D (Function.uncurry F)) (y,N y)‖ ≤ L) →
      (∀ y ∈ S, ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,N y)‖ ≤ L) →
      (∀ y ∈ S, ∀ v, ⟪N y,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ joP F (y,N y) v v) →
      ∃ e : E3 → Fin 2 → E3, let A := svShape S N
        (∀ y ∈ S, ‖N y‖ = 1 ∧
          (∀ v w, ⟪A y v,w⟫ = ⟪v,A y w⟫) ∧ A y (N y) = 0 ∧
          Orthonormal ℝ (e y) ∧ (∀ i, ⟪N y,e y i⟫ = 0) ∧
          joCurvature F (y,N y) (e y) (fun i => A y (e y i)) = 0) ∧
        ∀ φ : E3 → ℝ, HasCompactSupport (S.domRestrict φ) →
          (∃ C, LipschitzOnWith C φ S) →
          let Q := fun y => svQuadratic F S N e (y,svJet S N φ y)
          let B := fun y => (∑ i, ‖A y (e y i)‖ ^ 2) * φ y ^ 2
          let E := fun y => ‖gapTangentialGradient S (N y) φ y‖ ^ 2 + φ y ^ 2
          IntegrableOn Q S μ ∧ 0 ≤ (∫ y in S, Q y ∂μ) ∧
          IntegrableOn B S μ ∧ IntegrableOn E S μ ∧
          (∫ y in S, B y ∂μ) ≤ ((L ^ 2 / l + 3 * L) / (l / 2)) * ∫ y in S, E y ∂μ := by
  obtain ⟨N,hc,hN,hn⟩ := ts_normal hs hp
  refine ⟨N,hc,hN,hn,?_⟩
  intro F l L hl hb hh hg hstat hstable hL h₂ h₃ hell
  have h := sv_compact_stability hl hb hh hg hs hstat (hN.mono inter_subset_left)
    (fun y hy => hn y hy.1) hstable hL (fun y hy => h₂ y hy.1)
    (fun y hy => h₃ y hy.1) (fun y hy => hell y hy.1)
  rw [inter_eq_left.mpr hp.1] at h
  exact h

end RemovableSingularityLean.LocalGeometry
