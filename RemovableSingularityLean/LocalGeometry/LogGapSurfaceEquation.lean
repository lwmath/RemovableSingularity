/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceVariation

/-!
# The weak integrand on the positive surface

§2. Identify the scalar on the surface with the averaged
integrand in each chart. Both the height and the test covector are raised
with the same inverse frame.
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
  {G : Space × Space → ℝ} {ψ : Space → ℝ}

local notation "N" => (fun x => NormedSpace.normalize (d (X x)))
local notation "H" => (fun x => ‖d (X x)‖)
local notation "R" => (fun x => gapRaise (ContinuousLinearEquiv.symm (e x)))
local notation "F" => gapFrameDensity G X N i A
local notation "W" => gapTestJet R H

/-- The nonzero-height and zero-height terms identify simultaneously. -/
theorem gapSurfaceVariation_chart {x : Plane}
    (hs : IsOpen s) (hX : MapsTo X s S) (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hdn : ∀ x ∈ s, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hh : ContDiffOn ℝ 1 H s)
    (hL : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (F x) (t • W x))
    (hx : x ∈ s) (hψ : DifferentiableAt ℝ (ψ ∘ X) x) :
    gapSurfaceVariation G S d (X x) (gapSurfaceJet S d ψ (X x)) =
      gapWeakIntegrand R (fun y => gapP (F y) (W y)) (fun y => gapB (F y) (W y))
        (fun y => gapC (F y) (W y)) H (ψ ∘ X) x := by
  let J := (ContinuousLinearMap.id ℝ ℝ).prodMap (i x).toLinearMap.adjoint.toContinuousLinearMap
  have he : gapSurfaceDensity G S d (X x) = F x ∘ J :=
    gapSurfaceDensity_eq G (hn x hx) (hi x hx)
      (gapTangentialShape_chart hs hx hX hQ (hcov x hx) (hdX x hx) (hi x hx) (hdn x hx))
  have hd : DifferentiableAt ℝ H x :=
    (hh.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hf : DifferentiableAt ℝ (F x) (W x) := by
    have hu := hL x hx 1 (right_mem_Icc.mpr zero_le_one)
    rw [one_smul] at hu
    exact hu.differentiableAt (by decide)
  have hf₀ : DifferentiableAt ℝ (F x) 0 := by
    have hu := hL x hx 0 (left_mem_Icc.mpr zero_le_one)
    rw [zero_smul] at hu
    exact hu.differentiableAt (by decide)
  have hu (f : Space → ℝ) (hf' : DifferentiableAt ℝ (f ∘ X) x) :
      gapSurfaceJet S d f (X x) = (f (X x), i x (R x (fderiv ℝ (f ∘ X) x))) :=
    Prod.ext rfl (gapTangentialGradient_chart hs hx hX hQ (hcov x hx) (hdX x hx)
      (hn x hx) (hi x hx) hf')
  let u := R x (fderiv ℝ (ψ ∘ X) x)
  have ht := gap_frame_fderiv (i := i x) he (z := H x) (v := R x (fderiv ℝ H x))
    hf (ψ (X x)) u
  have hb := gap_frame_fderiv (i := i x) he (z := 0) (v := 0) hf₀ (ψ (X x)) u
  rw [map_zero] at hb
  unfold gapSurfaceVariation
  dsimp only
  rw [sub_apply, hu ψ hψ, hu (fun y => ‖d y‖) hd]
  exact (congrArg₂ (· - ·) ht hb).trans (fderiv_sub_zero_eq_gap (hL x hx) (ψ (X x)) u)

end RemovableSingularityLean.LocalGeometry
