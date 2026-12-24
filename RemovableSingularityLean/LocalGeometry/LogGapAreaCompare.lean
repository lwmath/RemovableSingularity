/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Hausdorff measure and the Jacobian of a parametrized patch

§2. Work with the same normalized Hausdorff
measure on the coordinate plane and in space. A local comparison with
one injective linear map suffices on each piece of a compact patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The area density relative to the coordinate plane. -/
@[expose] noncomputable def gapJac (f : Plane → Space) (x : Plane) : ℝ :=
  (fderiv ℝ f x).toLinearMap.normDet

/-- Base area in coordinates. Both the domain and codomain use the project's
two-dimensional normalization, including the factor π / 4. -/
@[expose] noncomputable def gapParamArea (f : Plane → Space) : Measure Plane :=
  (surfaceMeasure Plane).withDensity fun x => ENNReal.ofReal (gapJac f x)

variable {f g : Plane → Space} {s k : Set Plane} {K : ℝ}

theorem gapJac_nonneg (f : Plane → Space) (x : Plane) : 0 ≤ gapJac f x :=
  LinearMap.normDet_nonneg _

theorem gapJac_pos {x : Plane} (hi : Function.Injective (fderiv ℝ f x)) :
    0 < gapJac f x := by
  refine lt_of_le_of_ne (gapJac_nonneg f x) ?_
  intro h
  exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h.symm) (LinearMap.ker_eq_bot.mpr hi)

private theorem compare_images (hg : InjOn g s) (hK : 0 ≤ K)
    (h : ∀ y ∈ s, ∀ z ∈ s, dist (f y) (f z) ≤ K * dist (g y) (g z)) :
    surfaceMeasure Space (f '' s) ≤ ENNReal.ofReal K ^ 2 * surfaceMeasure Space (g '' s) := by
  let F := f ∘ Function.invFunOn g s
  have he (y : Plane) (hy : y ∈ s) : F (g y) = f y :=
    congrArg f (hg.leftInvOn_invFunOn hy)
  have heq : F '' (g '' s) = f '' s := by
    rw [← image_comp]
    exact EqOn.image_eq he
  have hlip : LipschitzOnWith K.toNNReal F (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [he y hy, he z hz, Real.coe_toNNReal _ hK]
    exact h y hy z hz
  have hb := hlip.hausdorffMeasure_image_le (d := (2 : ℕ)) (by norm_num)
  rw [heq, ENNReal.rpow_natCast, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hK] at hb
  norm_num only [Nat.cast_ofNat] at hb
  simp only [surfaceMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal K ^ 2)]
  exact mul_le_mul_right hb _

theorem gap_linear_area (A : Plane →L[ℝ] Space) (s : Set Plane) :
    surfaceMeasure Space (A '' s) =
      ENNReal.ofReal A.toLinearMap.normDet * surfaceMeasure Plane s := by
  have h := A.toLinearMap.hausdorffMeasure_image s
  rw [finrank_euclideanSpace_fin] at h
  norm_num only [Nat.cast_ofNat] at h
  simp only [surfaceMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal _)]
  exact congrArg (ENNReal.ofReal (Real.pi / 4) * ·) h

/-- Control both directions on every measurable piece of a neighborhood
by comparing the actual graph with the tangent map. -/
theorem gap_area_compare {x : Plane} (hs : MeasurableSet s) (hf : InjOn f s)
    (hi : Function.Injective (fderiv ℝ f x)) (hK : 0 ≤ K)
    (hd : ∀ y ∈ s, ∀ z ∈ s,
      dist (f y) (f z) ≤ K * dist (fderiv ℝ f x y) (fderiv ℝ f x z) ∧
      dist (fderiv ℝ f x y) (fderiv ℝ f x z) ≤ K * dist (f y) (f z))
    (hj : ∀ y ∈ s, gapJac f x ≤ K * gapJac f y ∧ gapJac f y ≤ K * gapJac f x) :
    surfaceMeasure Space (f '' s) ≤ ENNReal.ofReal K ^ 3 * gapParamArea f s ∧
    gapParamArea f s ≤ ENNReal.ofReal K ^ 3 * surfaceMeasure Space (f '' s) := by
  let A := fderiv ℝ f x
  have ha : surfaceMeasure Space (A '' s) =
      ∫⁻ _ in s, ENNReal.ofReal (gapJac f x) ∂surfaceMeasure Plane := by
    rw [setLIntegral_const, gap_linear_area]
    rfl
  have h₁ := compare_images (g := A) (f := f) hi.injOn hK
    (fun y hy z hz => (hd y hy z hz).1)
  have h₂ := compare_images (g := f) (f := A) hf hK
    (fun y hy z hz => (hd y hy z hz).2)
  have h₃ : surfaceMeasure Space (A '' s) ≤ ENNReal.ofReal K * gapParamArea f s := by
    rw [ha, gapParamArea, withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hj y hy).1
  have h₄ : gapParamArea f s ≤ ENNReal.ofReal K * surfaceMeasure Space (A '' s) := by
    rw [ha, gapParamArea, withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hj y hy).2
  constructor
  · rw [pow_succ, mul_assoc]
    exact h₁.trans (mul_le_mul_right h₃ _)
  · rw [pow_succ', mul_assoc]
    exact h₄.trans (mul_le_mul_right h₂ _)

end RemovableSingularityLean.LocalGeometry
