/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceEquation
public import RemovableSingularityLean.LocalGeometry.LogGapCutoffEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithmic and cutoff energies on the surface

§2 on the positive locus. Evaluate the two scalar functions
in coordinates, with the Hilbert–Schmidt curvature and the full induced
gradient. Keep the weak integrand intact for the partition argument.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

/-- The left-hand density on the positive surface. -/
@[expose] noncomputable def gapLogEnergy (S : Set Space) (d : Space → Space)
    (φ : Space → ℝ) (y : Space) : ℝ :=
  φ y ^ 2 * ‖gapTangentialGradient S (NormedSpace.normalize (d y))
    (fun z => Real.log ‖d z‖) y‖ ^ 2

/-- The right-hand density on the positive surface, in the orientation
chosen by the displacement. -/
@[expose] noncomputable def gapCutoffEnergy (S : Set Space) (d : Space → Space)
    (φ : Space → ℝ) (y : Space) : ℝ :=
  ‖gapTangentialGradient S (NormedSpace.normalize (d y)) φ y‖ ^ 2 +
    (1 + gapTangentialCurvature S d y ^ 2) * φ y ^ 2

/-- The test from §2. Its value is used only on the positive locus. -/
@[expose] noncomputable def gapQuotient (d : Space → Space) (φ : Space → ℝ) (y : Space) : ℝ :=
  φ y ^ 2 / ‖d y‖

variable {S : Set Space} {s : Set Plane} {X : Plane → Space} {p : Space}
  {Q : Space →L[ℝ] Plane} {i : Plane → Plane →ₗᵢ[ℝ] Space}
  {e : Plane → Plane ≃L[ℝ] Plane} {d : Space → Space} {A : Plane → Shape}
  {G : Space × Space → ℝ} {ψ : Space → ℝ}

local notation "N" => (fun x => NormedSpace.normalize (d (X x)))
local notation "H" => (fun x => ‖d (X x)‖)
local notation "R" => (fun x => gapRaise (ContinuousLinearEquiv.symm (e x)))
local notation "F" => gapFrameDensity G X N i A
local notation "W" => gapTestJet R H
variable {φ : Space → ℝ} {m L : ℝ}

/-- The norm of the surface logarithmic gradient in the tangent frame. -/
theorem gapLogEnergy_chart {x : Plane}
    (hs : IsOpen s) (hX : MapsTo X s S) (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hx : x ∈ s) (hlog : DifferentiableAt ℝ (fun z => Real.log (H z)) x) :
    gapLogEnergy S d φ (X x) = φ (X x) ^ 2 *
      ‖R x (fderiv ℝ (fun z => Real.log (H z)) x)‖ ^ 2 := by
  rw [gapLogEnergy, gapTangentialGradient_chart (f := fun z => Real.log ‖d z‖)
    hs hx hX hQ (hcov x hx) (hdX x hx) (hn x hx) (hi x hx) hlog, (i x).norm_map]
  rfl

/-- The full right-hand density in the same frame. -/
theorem gapCutoffEnergy_chart {x : Plane}
    (hs : IsOpen s) (hX : MapsTo X s S) (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hdn : ∀ x ∈ s, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hx : x ∈ s) (hφ : DifferentiableAt ℝ (φ ∘ X) x) :
    gapCutoffEnergy S d φ (X x) = ‖R x (fderiv ℝ (φ ∘ X) x)‖ ^ 2 +
      (1 + ‖A x‖ ^ 2) * φ (X x) ^ 2 := by
  rw [gapCutoffEnergy, gapTangentialGradient_chart hs hx hX hQ (hcov x hx) (hdX x hx)
    (hn x hx) (hi x hx) hφ, (i x).norm_map, gapTangentialCurvature_chart
    hs hx hX hQ (hcov x hx) (hdX x hx) (hn x hx) (hi x hx) (hdn x hx)]

/-- Young's inequality in ambient notation. No derivatives of partition
functions occur on the right. -/
theorem gapSurfaceVariation_le {x : Plane}
    (hs : IsOpen s) (hX : MapsTo X s S) (hQ : ∀ x ∈ s, Q (X x - p) = x)
    (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x))
    (hdX : ∀ x ∈ s, HasFDerivAt X ((i x).toContinuousLinearMap.comp
      (e x).toContinuousLinearMap) x)
    (hn : ∀ x ∈ s, ‖N x‖ = 1) (hi : ∀ x ∈ s, ∀ v, ⟪N x, i x v⟫ = 0)
    (hdn : ∀ x ∈ s, HasFDerivAt N ((i x).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (A x)).toContinuousLinearMap.comp (e x).toContinuousLinearMap)) x)
    (hh : ContDiffOn ℝ 1 H s)
    (hL : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 (F x) (t • W x))
    (hcoeff : ∀ x ∈ s,
      let P := gapP (F x) (W x)
      P.IsSymmetric ∧ (∀ v, m * ‖v‖ ^ 2 ≤ ⟪P v, v⟫ ∧ ⟪P v, v⟫ ≤ L * ‖v‖ ^ 2) ∧
      ‖gapB (F x) (W x)‖ ≤ L * (1 + ‖A x‖) ∧ |gapC (F x) (W x)| ≤ L * (1 + ‖A x‖ ^ 2))
    (hm : 0 < m) (hx : x ∈ s) (hp : 0 < H x) (hφ : DifferentiableAt ℝ (φ ∘ X) x) :
    gapSurfaceVariation G S d (X x) (gapSurfaceJet S d (gapQuotient d φ) (X x)) +
      m / 2 * gapLogEnergy S d φ (X x) ≤
      max (2 * L + 1) (2 * L ^ 2 + L) * gapCutoffEnergy S d φ (X x) := by
  have ha := (hh.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hb : DifferentiableAt ℝ (fun y => Real.log (H y)) x := ha.log hp.ne'
  obtain ⟨hd, hq⟩ := gap_test_hasFDerivAt (h := H) (x := x) hp ha hφ
  have hw := gapSurfaceVariation_chart (ψ := gapQuotient d φ) hs hX hQ hcov hdX hn hi hdn
    hh hL hx hq.differentiableAt
  obtain ⟨hsym, hP, hB, hc⟩ := hcoeff x hx
  rw [gapLogEnergy_chart hs hX hQ hcov hdX hn hi hx hb, gapCutoffEnergy_chart hs hX hQ hcov
    hdX hn hi hdn hx hφ, hw]
  have he : gapQuotient d φ ∘ X = fun u => (φ ∘ X) u ^ 2 / H u := rfl
  rw [he]
  simpa only [gapWeakIntegrand, hq.fderiv, hd, logGapTest, map_smul, map_sub] using!
    logGapTest_le hm hp hsym hP hB ((le_abs_self _).trans hc)
      (φ (X x)) (R x (fderiv ℝ (fun y => Real.log (H y)) x)) (R x (fderiv ℝ (φ ∘ X) x))

end RemovableSingularityLean.LocalGeometry
