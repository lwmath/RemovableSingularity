/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapPairedPatch
public import RemovableSingularityLean.LocalGeometry.LogGapPartition
import Mathlib.Tactic.Linarith

/-!
# Endpoint equations throughout a positive chart

§2. The height bound implies the operator norm bound
needed by the tube construction. A finite partition on each test support
gives both equations with respect to the same induced surface measure.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {X n : Plane → Space} {s : Set Plane}
  {i : Plane → Plane →ₗᵢ[ℝ] Space} {e : Plane → Plane ≃L[ℝ] Plane}
  {A : Plane → Shape} {h : Plane → ℝ}

variable {G : Space × Space → ℝ} {S T Ω Λ : Set Space}

/-- The Frobenius bound in the comparison estimate controls each
tangential direction used to construct the normal coordinates. -/
theorem gap_tube_small {B : Shape} {z ε : ℝ} {v : Plane} (hz : 0 ≤ z)
    (hε : ε ≤ 1 / 10) (hb : z * (1 + ‖B‖) + ‖v‖ ≤ ε) :
    z * ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ ≤ 1 / 2 := by
  have hop : ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ ≤ ‖B‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    have H := Matrix.frobenius_norm_mul B (Matrix.replicateCol Unit (WithLp.ofLp w))
    rw [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol,
      Matrix.frobenius_norm_replicateCol, WithLp.toLp_ofLp] at H
    exact H
  refine (mul_le_mul_of_nonneg_left hop hz).trans ?_
  linarith only [hb, hε, hz, norm_nonneg v]

/-- At each positive height the stationary base and comparison sheet
supply the two inputs to `gap_averaged_euler`. No window or time
interval needs to be supplied by the caller. -/
theorem gap_sheet_euler {ε : ℝ}
    (hS : stationary (fun y v => G (y, v)) S Ω)
    (hT : stationary (fun y v => G (y, v)) T Λ)
    (hG : ∀ (y v : Space) (r : ℝ), G (y, r • v) = |r| * G (y, v))
    (hs : IsOpen s) (hX : ContDiffOn ℝ 1 X s) (hn : ContDiffOn ℝ 1 n s)
    (hh : ContDiffOn ℝ 1 h s)
    (hunit : ∀ x ∈ s, ‖n x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪n x, i x v⟫ = 0)
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hdn : ∀ x ∈ s, HasFDerivAt n ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hframe : ∀ v, ContinuousOn (fun x => i x v) s)
    (he : ∀ v, ContinuousOn (fun x => (e x).symm v) s)
    (hA : ContinuousOn A s)
    (hbase : MapsTo X s S) (hgraph : MapsTo (fun x => X x + h x • n x) s T)
    (hpos : ∀ x ∈ s, 0 < h x)
    (hε : ε ≤ 1 / 10)
    (hbound : ∀ x ∈ s, h x * (1 + ‖A x‖) + ‖gapRaise (e x).symm (fderiv ℝ h x)‖ ≤ ε)
    (hregS : ∀ x ∈ s, ∀ v : Space, v ≠ 0 → ContDiffAt ℝ 1 G (X x, v))
    (hregT : ∀ x ∈ s, ∀ v : Space, v ≠ 0 → ContDiffAt ℝ 1 G (X x + h x • n x, v))
    (hΩ : ∀ x ∈ s, Ω ∈ 𝓝 (X x)) (hΛ : ∀ x ∈ s, Λ ∈ 𝓝 (X x + h x • n x)) :
    let R := fun x => gapRaise (e x).symm
    let L := gapFrameDensity G X n i A
    ∀ ψ : Plane → ℝ, HasCompactSupport (s.domRestrict ψ) → ContDiffOn ℝ 1 ψ s →
      (IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) ψ) s (gapParamArea X) ∧
        (∫ y in s, gapEulerIntegrand R L (gapTestJet R h) ψ y ∂gapParamArea X) = 0) ∧
      (IntegrableOn (gapEulerIntegrand R L 0 ψ) s (gapParamArea X) ∧
        (∫ y in s, gapEulerIntegrand R L 0 ψ y ∂gapParamArea X) = 0) := by
  intro R L ψ hc hd
  have hsmall (x) (hx : x ∈ s) := gap_tube_small (hpos x hx).le hε (hbound x hx)
  have H (x : s) := exists_gap_paired_patch hS hT hG hs hX hn hh hunit hi hdX hdn
    hframe he hA hbase hgraph hpos hsmall hregS hregT x.property
    (hΩ _ x.property) (hΛ _ x.property)
  choose D ho hx _ hlocal using H
  have hcov : s ⊆ ⋃ x, D x := fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩
  exact ⟨gapEulerIntegrand_of_local hs ho hcov (fun x η _ hη ht => (hlocal x η hη ht).1) ψ hc hd,
    gapEulerIntegrand_of_local hs ho hcov (fun x η _ hη ht => (hlocal x η hη ht).2) ψ hc hd⟩

end RemovableSingularityLean.LocalGeometry
