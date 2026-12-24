/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-!
# Local comparison with the tangent map

For the chart area calculation in §2, compare all pairs of
points in a small patch with their images under the derivative at its center.
The area factor is continuous by the Gram determinant formula.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)

variable {f : E → W} {x : E}

private theorem gap_norm_comparison {a b : W} {K : ℝ} (hK : 1 < K)
    (h : K * ‖a - b‖ ≤ (K - 1) * ‖b‖) :
    ‖a‖ ≤ K * ‖b‖ ∧ ‖b‖ ≤ K * ‖a‖ := by
  have he := abs_le.mp (abs_norm_sub_norm_le a b)
  constructor
  · linarith only [he.2, h, le_mul_of_one_le_left (norm_nonneg (a - b)) hK.le]
  · linarith only [h, mul_le_mul_of_nonneg_left he.1 (zero_le_one.trans hK.le)]

/-- On one open patch the distances of the immersion and its tangent map
bound each other with any prescribed factor greater than one. -/
theorem gap_metric_comparison (hf : ContDiffAt ℝ 1 f x)
    (hi : Function.Injective (fderiv ℝ f x)) {K : ℝ} (hK : 1 < K) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U,
      dist (f y) (f z) ≤ K * dist (fderiv ℝ f x y) (fderiv ℝ f x z) ∧
      dist (fderiv ℝ f x y) (fderiv ℝ f x z) ≤ K * dist (f y) (f z) := by
  obtain ⟨C, hC, hlow⟩ :=
    (fderiv ℝ f x).toLinearMap.injective_iff_antilipschitz.mp hi
  have hc : 0 < (C : ℝ) := hC
  have hk : 0 < K := zero_lt_one.trans hK
  let ε := (K - 1) / C / K
  have hε : 0 < ε := div_pos (div_pos (sub_pos.mpr hK) hc) hk
  have he := (hf.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.def hε
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_self_iff] at he
  obtain ⟨s, hs, hpair⟩ := he
  obtain ⟨U, hUs, hU, hx⟩ := mem_nhds_iff.mp hs
  refine ⟨U, hU, hx, fun y hy z hz => ?_⟩
  let L := fderiv ℝ f x
  have h₁ := hpair (mk_mem_prod (hUs hy) (hUs hz))
  change ‖f y - f z - L (y - z)‖ ≤ ε * ‖y - z‖ at h₁
  have h₂ : dist y z ≤ C * dist (L y) (L z) := hlow.le_mul_dist y z
  rw [dist_eq_norm, dist_eq_norm] at h₂ ⊢
  apply gap_norm_comparison hK
  rw [map_sub] at h₁
  calc
    _ ≤ K * (ε * (C * ‖L y - L z‖)) :=
      mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ hε.le)) hk.le
    _ = _ := by
      unfold ε
      rw [← mul_assoc, mul_div_cancel₀ _ hk.ne', ← mul_assoc, div_mul_cancel₀ _ hc.ne']

/-- The area density varies continuously, even where the derivative drops rank. -/
theorem continuousAt_gap_normDet (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (fun y => (fderiv ℝ f y).toLinearMap.normDet) x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hG : Continuous (fun L : E →L[ℝ] W => Matrix.gram ℝ (fun i => L (b i))) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.gram_apply]
    exact (continuous_id.clm_apply continuous_const).inner
      (continuous_id.clm_apply continuous_const)
  have hJ : Continuous (fun L : E →L[ℝ] W => L.toLinearMap.normDet) := by
    refine hG.matrix_det.sqrt.congr fun L => ?_
    have h : L.toLinearMap.normDet ^ 2 = (Matrix.gram ℝ (fun i => L (b i))).det :=
      L.toLinearMap.normDet_sq_eq_det_gram b
    exact (congrArg Real.sqrt h.symm).trans (Real.sqrt_sq L.toLinearMap.normDet_nonneg)
  exact hJ.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)

end RemovableSingularityLean.LocalGeometry

end
