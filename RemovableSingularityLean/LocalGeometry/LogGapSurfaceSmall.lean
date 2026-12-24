/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceLocal
public import RemovableSingularityLean.LocalGeometry.LogGapStationaryEquation

/-!
# Intrinsic smallness on the positive locus

The derivative of the oriented normal on tangent directions is the
shape matrix. Transfer the height hypothesis without changing ε. This
also supplies the joint differentiability needed to compare first
variations across chart overlaps.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {S : Set Space} {s : Set Plane} {X : Plane → Space} {p : Space}
  {Q : Space →L[ℝ] Plane} {i : Plane → Plane →ₗᵢ[ℝ] Space}
  {e : Plane → Plane ≃L[ℝ] Plane} {d : Space → Space} {A : Plane → Shape}
  {G : Space × Space → ℝ} {m L ε : ℝ} {U : Set Space}

local notation "N" => (fun x => NormedSpace.normalize (d (X x)))
local notation "H" => (fun x => ‖d (X x)‖)
local notation "R" => (fun x => gapRaise (ContinuousLinearEquiv.symm (e x)))
local notation "F" => gapFrameDensity G X N i A
local notation "W" => gapTestJet R H

/-- Smallness of the height, curvature and slope in the chart. -/
theorem gap_small_in_frame
    (hs : IsOpen s) (hX : MapsTo X s S) (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hdn : ∀ x ∈ s, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hh : ContDiffOn ℝ 1 H s)
    (hb : ∀ y ∈ S, ‖d y‖ * (1 + gapTangentialCurvature S d y) +
      ‖gapTangentialGradient S (NormedSpace.normalize (d y)) (fun z => ‖d z‖) y‖ ≤ ε) :
    ∀ x ∈ s, H x * (1 + ‖A x‖) + ‖R x (fderiv ℝ H x)‖ ≤ ε := by
  intro x hx
  have ha := hb _ (hX hx)
  rw [gapTangentialCurvature_chart hs hx hX hQ (hcov x hx) (hdX x hx)
    (hn x hx) (hi x hx) (hdn x hx), gapTangentialGradient_chart (f := fun z => ‖d z‖)
    hs hx hX hQ (hcov x hx) (hdX x hx) (hn x hx) (hi x hx)
    ((hh.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero), (i x).norm_map] at ha
  exact ha

/-- Smoothness along the averaging segment in the actual orthonormal frame. -/
theorem gap_segment_in_frame
    (hg : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hU : IsOpen U)
    (hreg : ∀ y ∈ U, ∀ r : Space, r ≠ 0 → ContDiffAt ℝ 3 G (y, r))
    (hunit : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ‖fderiv ℝ G (y, r)‖ ≤ L ∧
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (y, r)) ≤ L ∧
      ‖iteratedFDeriv ℝ 3 G (y, r)‖ ≤ L)
    (hell : ∀ y ∈ U, ∀ r : Space, ‖r‖ = 1 → ∀ u : Space, ⟪r, u⟫ = 0 →
      m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) (y, r) (0, u) (0, u))
    (hm : 0 < m) (hL : 0 < L)
    (he : ε ≤ 1 / 10) (hε : 16 * L * (5 * ε) ≤ m / 2)
    (hmargin : ∀ x ∈ s, closedBall (X x) ε ⊆ U)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hb : ∀ x ∈ s, H x * (1 + ‖A x‖) + ‖R x (fderiv ℝ H x)‖ ≤ ε) :
    ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (F x) (t • W x) := by
  intro x hx
  have heq : F x =
      G ∘ gapJet (X x) (N x) (i x) (gapFrameCofactor (A x)) (A x).trace (A x).det := by
    funext p
    rw [Function.comp_apply, gapJet_eq_of_frame]
    rfl
  rw [heq]
  exact (gap_coefficient_bounds (w := W x) hU (hmargin x hx)
    (fun y _ r t ht => by rw [hg, abs_of_pos ht]) hreg hunit
    (fun y hy => hell y hy (N x) (hn x hx)) (hn x hx) (hi x hx)
    (gapFrame_bounds (A x)).1 (gapFrame_bounds (A x)).2.1 (gapFrame_bounds (A x)).2.2
    hm hL he hε (norm_nonneg _) (hb x hx)).1

end RemovableSingularityLean.LocalGeometry
