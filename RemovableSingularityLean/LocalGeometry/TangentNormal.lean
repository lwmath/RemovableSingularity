/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt

/-!
# Normal derivatives on an embedded surface

§2. Use the existing Hilbert–Schmidt curvature. The projected
shape operator is a derivative within the surface of a local choice
of unit normal. No global orientation is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

open scoped Manifold

theorem exists_tangent_equation (hS : embedded_surface S) (hx : x ∈ S) :
    ∃ f, defines_surface_at 2 f S x ∧ gapBaseNormal S x = gapLocalNormal f := by
  have he := hS x hx
  exact ⟨he.choose, he.choose_spec, by rw [gapBaseNormal, dite_eq_left he]⟩

theorem norm_gapBaseNormal (hS : embedded_surface S) (hx : x ∈ S) :
    ‖gapBaseNormal S x x‖ = 1 := by
  obtain ⟨f, hf, he⟩ := exists_tangent_equation hS hx
  rw [he]
  exact (gap_local_normal_eventually hf).self_of_nhds.2.1

theorem norm_gapTangentialShape_le (S : Set Space) (d : Space → Space) (x v : Space) :
    ‖gapTangentialShape S d x v‖ ≤ gapTangentialCurvature S d x * ‖v‖ := by
  let D := gapTangentialShape S d x
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  calc
    ‖D v‖ = ‖∑ j, (b.repr v j) • D (b j)‖ := by
      simp_rw [← map_smul, ← map_sum, b.sum_repr]
    _ ≤ ∑ j, ‖D (b j)‖ * |⟪b j, v⟫| := by
      simpa only [norm_smul, Real.norm_eq_abs, b.repr_apply_apply, mul_comm] using
        norm_sum_le Finset.univ (fun j => (b.repr v j) • D (b j))
    _ ≤ gapTangentialCurvature S d x * ‖v‖ := by
      unfold gapTangentialCurvature
      simpa only [sq_abs, b.sum_sq_inner_right, Real.sqrt_sq (norm_nonneg v)] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖D (b j)‖) (fun j => |⟪b j, v⟫|)

private theorem tangent_normal_zero (hx : x ∈ S) (hf : defines_surface_at 2 f S x) :
    HasFDerivWithinAt (fun _ => (0 : ℝ)) (innerSL ℝ (gapLocalNormal f x)) S x := by
  have hd := ((contMDiffAt_iff_contDiffAt.mp hf.1).differentiableAt (by decide)).hasFDerivAt
  have hz : (fun _ => (0 : ℝ)) =ᶠ[𝓝[S] x] f := by
    filter_upwards [self_mem_nhdsWithin, hf.2.2.filter_mono nhdsWithin_le_nhds] with z hz he
    exact (he.mp hz).symm
  have hd' := hd.hasFDerivWithinAt.congr_of_eventuallyEq hz (hz.self_of_nhdsWithin hx)
  have he : innerSL ℝ (gapLocalNormal f x) = ‖gradient f x‖⁻¹ • fderiv ℝ f x := by
    ext v
    simp [gapLocalNormal, NormedSpace.normalize, inner_gradient_left]
  rw [he]
  simpa only [Pi.smul_def, smul_zero] using hd'.const_smul ‖gradient f x‖⁻¹

/-- A representative of the relative derivative that kills the normal direction. -/
theorem hasFDerivWithinAt_gapLocalNormal_shape (hx : x ∈ S)
    (hf : defines_surface_at 2 f S x) :
    HasFDerivWithinAt (gapLocalNormal f) (gapTangentialShape S (gapLocalNormal f) x) S x := by
  let N := gapLocalNormal f
  have hn := (gap_local_normal_eventually hf).self_of_nhds
  have hn' : NormedSpace.normalize (N x) = N x := by
    simp only [N, NormedSpace.normalize, hn.2.1, inv_one, one_smul]
  have hnorm : (fun y => NormedSpace.normalize (N y)) =ᶠ[𝓝[S] x] N := by
    filter_upwards [(gap_local_normal_eventually hf).filter_mono nhdsWithin_le_nhds] with y hy
    simp only [N, NormedSpace.normalize, hy.2.1, inv_one, one_smul]
  have hi : HasFDerivWithinAt (fun y => y)
      (ContinuousLinearMap.id ℝ Space - (innerSL ℝ (N x)).smulRight (N x)) S x := by
    have hz := (tangent_normal_zero hx hf).smul_const (N x)
    simpa only [Pi.sub_def, zero_smul, sub_zero, id_eq] using
      (hasFDerivWithinAt_id (𝕜 := ℝ) (s := S) (x := x)).sub hz
  have hd := (hn.1.differentiableAt one_ne_zero).differentiableWithinAt (s := S)
  unfold gapTangentialShape
  rw [show NormedSpace.normalize (gapLocalNormal f x) = _ from hn',
    hnorm.fderivWithin_eq_of_mem hx]
  exact hd.hasFDerivWithinAt.comp (f := fun z => z) (g := N) x hi (mapsTo_id S)

end RemovableSingularityLean.LocalGeometry
