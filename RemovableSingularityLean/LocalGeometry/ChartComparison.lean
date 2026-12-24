/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Tactic.NormNum

/-!
# Area of a flat patch

§2. The Hausdorff comparison is valid also for the extended
distance on the manifold. For an injective map on a two-plane the exact
factor is the two-dimensional Jacobian.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace

variable {M N : Type*} [EMetricSpace M] [EMetricSpace N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- A secant bound suffices for the comparison even if the image maps
are not one-to-one on the parameter set. -/
theorem chart_area_le {f : E3 → M} {g : E3 → N} {s : Set E3} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ s, ∀ z ∈ s, edist (f y) (f z) ≤ ENNReal.ofReal K * edist (g y) (g z)) :
    surfaceMeasure M (f '' s) ≤ ENNReal.ofReal K ^ 2 * surfaceMeasure N (g '' s) := by
  let F := f ∘ Function.invFunOn g s
  have he (y : E3) (hy : y ∈ s) : F (g y) = f y := by
    have H := h _ (Function.invFunOn_apply_mem (f := g) hy) _ hy
    rw [Function.invFunOn_apply_eq (f := g) hy, edist_self, mul_zero] at H
    exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp H)
  have heq : F '' (g '' s) = f '' s := by
    rw [← image_comp]
    exact EqOn.image_eq he
  have hlip : LipschitzOnWith K.toNNReal F (g '' s) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [he y hy, he z hz, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hK]
    exact h y hy z hz
  have hb := hlip.hausdorffMeasure_image_le (d := (2 : ℕ)) (by norm_num)
  rw [heq, ENNReal.rpow_natCast, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hK] at hb
  norm_num only [Nat.cast_ofNat] at hb
  simp only [surfaceMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal K ^ 2)]
  exact mul_le_mul_right hb _

theorem chart_area_le_dist {V W : Type*} [MetricSpace V] [MetricSpace W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    {f : E3 → V} {g : E3 → W} {s : Set E3} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ s, ∀ z ∈ s, dist (f y) (f z) ≤ K * dist (g y) (g z)) :
    surfaceMeasure V (f '' s) ≤ ENNReal.ofReal K ^ 2 * surfaceMeasure W (g '' s) := by
  apply chart_area_le hK
  intro y hy z hz
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal (h y hy z hz)

/-- The normalized measure transforms on an arbitrary subset of the
tangent plane. Both Hausdorff measures carry the same normalization. -/
theorem chart_flat_area {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (L : E3 →L[ℝ] V)
    {n : E3} (hn : ‖n‖ = 1) (p : E3 → (ℝ ∙ n)ᗮ) (s : Set E3) :
    surfaceMeasure V ((fun y => L (p y)) '' s) =
      ENNReal.ofReal (L.toLinearMap.domRestrict (ℝ ∙ n)ᗮ).normDet *
        surfaceMeasure E3 ((fun y => (p y : E3)) '' s) := by
  let P := (ℝ ∙ n)ᗮ
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : Module.finrank ℝ P = 2 :=
    Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hL := (L.toLinearMap.domRestrict P).hausdorffMeasure_image (p '' s)
  have hP := P.subtype.hausdorffMeasure_image (p '' s)
  rw [hd, image_image] at hL hP
  rw [show P.subtype.normDet = 1 from P.subtypeₗᵢ.normDet_eq_one,
    ENNReal.ofReal_one, one_mul] at hP
  norm_num only [Nat.cast_ofNat] at hL hP
  simp only [surfaceMeasure, smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal _)]
  exact congrArg (ENNReal.ofReal (Real.pi / 4) * ·)
    (hL.trans (congrArg (ENNReal.ofReal (L.toLinearMap.domRestrict P).normDet * ·) hP.symm))

end RemovableSingularityLean.LocalGeometry
