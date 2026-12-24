/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarArea
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FinCases

/-!
# Integration in a polar chart of a graph

§2. Use Euclidean volume on the base of the graph and product Lebesgue measure
in the parameters. The change of variables applies on a single injective patch.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Module Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def planeCoords (b : OrthonormalBasis (Fin 2) ℝ E) :
    E ≃L[ℝ] ℝ × ℝ :=
  (b.repr.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ))).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private theorem det_planeCoords_comp (b : OrthonormalBasis (Fin 2) ℝ E)
    (L : (ℝ × ℝ) →L[ℝ] E) :
    ((planeCoords b).toContinuousLinearMap.comp L).det =
      (LinearMap.toMatrix (Basis.finTwoProd ℝ) b.toBasis L.toLinearMap).det := by
  let c := Basis.finTwoProd ℝ
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix c]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
    Basis.coe_finTwoProd_repr]
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem planeCoords_preserving (b : OrthonormalBasis (Fin 2) ℝ E) :
    MeasurePreserving (planeCoords b) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 2)).comp b.measurePreserving_repr)

/-- Pull back a nonnegative weighted graph area to the plane of parameters.
The weight may depend on the point of the graph through its base coordinates. -/
theorem lintegral_graph_area_eq_polarDensity (hdim : finrank ℝ E = 2)
    {F : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (hf : ∀ q ∈ D, DifferentiableAt ℝ F q) (hinj : InjOn F D) (u : E → ℝ) (w : E → ℝ≥0∞) :
    (∫⁻ x in F '' D, w x * ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2))) =
      ∫⁻ q in D, w (F q) *
        ENNReal.ofReal (polarDensity (fderiv ℝ u (F q)) (fderiv ℝ F q)) := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let e := planeCoords b
  let g := fun x => w x * ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2))
  have hchange : (∫⁻ x in F '' D, g x) = ∫⁻ y in (e ∘ F) '' D, g (e.symm y) := by
    have h := (planeCoords_preserving b).setLIntegral_comp_emb e.toHomeomorph.measurableEmbedding
      (g ∘ e.symm) (F '' D)
    simpa only [e, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, image_image] using h
  have hd : ∀ q ∈ D, HasFDerivWithinAt (e ∘ F)
      (e.toContinuousLinearMap.comp (fderiv ℝ F q)) D q :=
    fun q hq => (e.hasFDerivAt.comp q (hf q hq).hasFDerivAt).hasFDerivWithinAt
  have hi : InjOn (e ∘ F) D := fun _ hx _ hy he => hinj hx hy (e.injective he)
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [hchange, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD hd hi]
  apply lintegral_congr
  intro q
  rw [Function.comp_apply, e.symm_apply_apply, polarDensity_eq_abs_det_mul b,
    ENNReal.ofReal_mul (abs_nonneg _), det_planeCoords_comp, mul_left_comm]

end RemovableSingularityLean.LocalGeometry
