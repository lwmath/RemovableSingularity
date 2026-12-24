/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapAreaCompare
import RemovableSingularityLean.LocalGeometry.LogGapArea
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Surface measure in polar coordinates

§2. The Gram determinant gives both regularity and the area density of
an injective polar patch. The parameter plane and space carry the same
two-dimensional Hausdorff normalization.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Area of the parallelogram spanned by the radial and angular derivatives. -/
theorem normDet_polar_columns {L : Plane →L[ℝ] Space} {j : ℝ}
    (ht : ⟪L (b 0), L (b 0)⟫ = 1) (ho : ⟪L (b 0), L (b 1)⟫ = 0)
    (ha : ⟪L (b 1), L (b 1)⟫ = j ^ 2) :
    L.toLinearMap.normDet = |j| := by
  have he : L.toLinearMap.normDet ^ 2 = (Matrix.gram ℝ (fun i => L (b i))).det :=
    L.toLinearMap.normDet_sq_eq_det_gram b
  rw [← sq_eq_sq₀ L.toLinearMap.normDet_nonneg (abs_nonneg _), he, sq_abs,
    Matrix.det_fin_two, Matrix.gram_apply, Matrix.gram_apply, Matrix.gram_apply,
    ht, ho, ha, one_mul, zero_mul, sub_zero]

/-- The area element on a compact injective patch with positive angular factor.
Positivity rules out singular points of the differential. -/
theorem surfaceMeasure_polar_image {X : Plane → Space} {D : Set Plane} {j : Plane → ℝ}
    (hD : IsCompact D) (hinj : InjOn X D) (hX : ∀ q ∈ D, ContDiffAt ℝ 1 X q)
    (hj : ∀ q ∈ D, 0 < j q)
    (hg : ∀ q ∈ D, let L := fderiv ℝ X q
      ⟪L (b 0), L (b 0)⟫ = 1 ∧ ⟪L (b 0), L (b 1)⟫ = 0 ∧ ⟪L (b 1), L (b 1)⟫ = j q ^ 2) :
    surfaceMeasure Space (X '' D) =
      ∫⁻ q in D, ENNReal.ofReal (j q) ∂surfaceMeasure Plane := by
  have hJ (q : Plane) (hq : q ∈ D) : gapJac X q = j q := by
    obtain ⟨ht, ho, ha⟩ := hg q hq
    exact (normDet_polar_columns ht ho ha).trans (abs_of_pos (hj q hq))
  have hi (q : Plane) (hq : q ∈ D) : Function.Injective (fderiv ℝ X q) := by
    change Function.Injective (fderiv ℝ X q).toLinearMap
    apply LinearMap.ker_eq_bot.mp
    by_contra h
    exact (hj q hq).ne' ((hJ q hq).symm.trans (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h))
  rw [gap_area_image hD hinj hX hi hD.measurableSet (Subset.refl D),
    gapParamArea, withDensity_apply _ hD.measurableSet]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hD.measurableSet] with q hq
  rw [hJ q hq]

end RemovableSingularityLean.LocalGeometry
