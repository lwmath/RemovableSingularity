/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapBounds
public import RemovableSingularityLean.LocalGeometry.LogGapFrame
public import RemovableSingularityLean.LocalGeometry.LogGapLipschitz

/-!
# Averaged Euler equation with uniform coefficients on a base chart

§2. Use the same normal graph density for the two C¹ endpoint
equations and every averaged coefficient. The curvature is the Frobenius
norm of the shape matrix in an orthonormal tangent frame. The measure on
the base already includes its area density.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The density of §2, using position, oriented normal and tangent frame on the base. -/
@[expose] noncomputable def gapFrameDensity (G : W × W → ℝ) (X n : E → W)
    (i : E → Plane →ₗᵢ[ℝ] W) (A : E → Shape) (x : E) (p : ℝ × Plane) : ℝ :=
  G (X x + p.1 • n x, (1 + p.1 • A x).det • n x -
    i x (gapFrameCofactor (1 + p.1 • A x) p.2))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : W × W → ℝ} {X n : E → W} {i : E → Plane →ₗᵢ[ℝ] W} {A : E → Shape}
  {R : E → (E →L[ℝ] ℝ) →ₗ[ℝ] Plane} {h : E → ℝ}
  {s : Set E} {μ ν : Measure E} [ν.IsAddHaarMeasure] {U : Set W} {ε m L : ℝ}

/-- The analytic implication on the positive locus. Use `exists_gap_threshold`
before fixing the chart data. The endpoint identities are for compactly
supported C¹ functions. The conclusion holds for every Lipschitz test
with compact relative support. -/
theorem gap_averaged_euler
    (hU : IsOpen U)
    (hhom : ∀ y ∈ U, ∀ r : W, ∀ t : ℝ, 0 < t → G (y, t • r) = t * G (y, r))
    (hreg : ∀ y ∈ U, ∀ r : W, r ≠ 0 → ContDiffAt ℝ 3 G (y, r))
    (hunit : ∀ y ∈ U, ∀ r : W, ‖r‖ = 1 → ‖fderiv ℝ G (y, r)‖ ≤ L ∧
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, r)) ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (y, r)‖ ≤ L)
    (hell : ∀ y ∈ U, ∀ r : W, ‖r‖ = 1 → ∀ u : W, ⟪r, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, r) (0, u) (0, u))
    (hm : 0 < m) (hL : 0 < L)
    (he : ε ≤ 1 / 10) (hε : 16 * L * (5 * ε) ≤ m / 2)
    (hs : IsOpen s) (hμ : μ.restrict s ≪ ν)
    (hmargin : ∀ x ∈ s, closedBall (X x) ε ⊆ U)
    (hn : ∀ x ∈ s, ‖n x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0)
    (hz : ∀ x ∈ s, 0 ≤ h x)
    (hw : ∀ x ∈ s, h x * (1 + ‖A x‖) + ‖R x (fderiv ℝ h x)‖ ≤ ε)
    (h₁ : ∀ η : E → ℝ, HasCompactSupport (s.domRestrict η) → ContDiffOn ℝ 1 η s →
      IntegrableOn (gapEulerIntegrand R (gapFrameDensity G X n i A) (gapTestJet R h) η) s μ ∧
      (∫ x in s, gapEulerIntegrand R (gapFrameDensity G X n i A) (gapTestJet R h) η x ∂μ) = 0)
    (h₀ : ∀ η : E → ℝ, HasCompactSupport (s.domRestrict η) → ContDiffOn ℝ 1 η s →
      IntegrableOn (gapEulerIntegrand R (gapFrameDensity G X n i A) 0 η) s μ ∧
      (∫ x in s, gapEulerIntegrand R (gapFrameDensity G X n i A) 0 η x ∂μ) = 0) :
    let F := gapFrameDensity G X n i A
    let w := gapTestJet R h
    let P := fun x => gapP (F x) (w x)
    let B := fun x => gapB (F x) (w x)
    let c := fun x => gapC (F x) (w x)
    (∀ x ∈ s, (P x).IsSymmetric ∧
      (∀ v, m / 8 * ‖v‖ ^ 2 ≤ ⟪P x v, v⟫ ∧ ⟪P x v, v⟫ ≤ 1024 * L * ‖v‖ ^ 2) ∧
      ‖B x‖ ≤ 1024 * L * (1 + ‖A x‖) ∧ |c x| ≤ 1024 * L * (1 + ‖A x‖ ^ 2)) ∧
    ∀ ψ : E → ℝ, HasCompactSupport (s.domRestrict ψ) → (∃ K, LipschitzOnWith K ψ s) →
      IntegrableOn (gapWeakIntegrand R P B c h ψ) s μ ∧
      (∫ x in s, gapWeakIntegrand R P B c h ψ x ∂μ) = 0 := by
  intro F w P B c
  have heq (x : E) : F x =
      G ∘ gapJet (X x) (n x) (i x) (gapFrameCofactor (A x)) (A x).trace (A x).det := by
    funext p
    rw [Function.comp_apply, gapJet_eq_of_frame]
    rfl
  have hpoint (x : E) (hx : x ∈ s) :=
    gap_coefficient_bounds (w := w x) hU (hmargin x hx) hhom hreg hunit
      (fun y hy => hell y hy (n x) (hn x hx)) (hn x hx) (hi x hx) (gapFrame_bounds (A x)).1
      (gapFrame_bounds (A x)).2.1 (gapFrame_bounds (A x)).2.2 hm hL he hε (hz x hx) (hw x hx)
  constructor
  · intro x hx
    unfold P B c
    rw [heq]
    exact (hpoint x hx).2
  · refine gapWeakIntegrand_of_euler_lipschitz hs hμ ?_ h₁ h₀
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    change ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (F x) (t • w x)
    rw [heq]
    exact (hpoint x hx).1

end RemovableSingularityLean.LocalGeometry
