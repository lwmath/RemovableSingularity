/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrating the ray estimate in angle

§4. Slice a measurable parameter domain at each angle. On an
injective polar patch the Jacobi factor agrees with the area density,
so only the restriction of the integrands to the patch matters.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal

private theorem mass_slice {D : Set (ℝ × ℝ)} (hD : MeasurableSet D)
    (f : ℝ × ℝ → ℝ≥0∞) (θ : ℝ) :
    (∫⁻ r, D.indicator f (r, θ)) = ∫⁻ r in {r | (r, θ) ∈ D}, f (r, θ) := by
  have hm : MeasurableSet {r | (r, θ) ∈ D} :=
    hD.preimage (measurable_id.prodMk measurable_const)
  rw [← lintegral_indicator hm]
  apply lintegral_congr
  intro r
  by_cases hr : (r, θ) ∈ D <;> simp [hr]

/-- Integrate inequalities on the radial sections of an arbitrary measurable
parameter set. Both weights need only be measurable almost everywhere there. -/
theorem mass_angle_fubini {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ≥0∞} {A : ℝ≥0∞}
    (hD : MeasurableSet D) (hf : AEMeasurable f (volume.restrict D))
    (hg : AEMeasurable g (volume.restrict D))
    (h : ∀ θ : ℝ, (∫⁻ r in {r | (r, θ) ∈ D}, f (r, θ)) ≤
      A * ∫⁻ r in {r | (r, θ) ∈ D}, g (r, θ)) :
    (∫⁻ q in D, f q) ≤ A * ∫⁻ q in D, g q := by
  have hf' : AEMeasurable (D.indicator f) (volume.prod volume) :=
    (aemeasurable_indicator_iff hD).mpr hf
  have hg' : AEMeasurable (D.indicator g) (volume.prod volume) :=
    (aemeasurable_indicator_iff hD).mpr hg
  rw [← lintegral_indicator hD, ← lintegral_indicator hD, Measure.volume_eq_prod,
    lintegral_prod_symm _ hf', lintegral_prod_symm _ hg',
    ← lintegral_const_mul'' A hg'.lintegral_prod_left']
  apply lintegral_mono
  intro θ
  simpa only [mass_slice hD] using h θ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem mass_density_continuous :
    Continuous (fun z : (E →L[ℝ] ℝ) × ((ℝ × ℝ) →L[ℝ] E) => polarDensity z.1 z.2) := by
  simp only [polarDensity, Matrix.det_fin_two, Matrix.of_apply, graphMetric]
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transfer the integrated ray bound to graph area on one injective
patch. The ray assumptions are precisely those of the polar area formula. -/
theorem mass_angle {u : E → ℝ} {F V : ℝ × ℝ → E} {D : Set (ℝ × ℝ)} {J : ℝ × ℝ → ℝ}
    {W G : E → ℝ≥0∞} {A : ℝ≥0∞}
    (hd : Module.finrank ℝ E = 2) (hD : MeasurableSet D) (hi : InjOn F D)
    (hr : ∀ q ∈ D, 0 < q.1 ∧ ∃ (I : Set ℝ) (d : ℝ → ℝ) (N : ℝ → E),
      Icc 0 q.1 ⊆ I ∧ IsGraphPolarRay u F V q.2 I (fun s => J (s, q.2)) d N)
    (hf : ∀ q ∈ D, ∀ s ∈ Ioc 0 q.1, DifferentiableAt ℝ F (s, q.2))
    (hreg : ∀ q ∈ D, ∀ s ∈ Ioc 0 q.1, Function.Injective (fderiv ℝ F (s, q.2)))
    (hW : Measurable W) (hG : Measurable G)
    (h : ∀ θ : ℝ, (∫⁻ r in {r | (r, θ) ∈ D}, W (F (r, θ)) * ENNReal.ofReal (J (r, θ))) ≤
      A * ∫⁻ r in {r | (r, θ) ∈ D}, G (F (r, θ)) * ENNReal.ofReal (J (r, θ))) :
    (∫⁻ x in F '' D, W x * ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2))) ≤
      A * ∫⁻ x in F '' D, G x * ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2)) := by
  have hc : ContinuousOn F D := fun q hq =>
    (hf q hq _ (right_mem_Ioc.mpr (hr q hq).1)).continuousAt.continuousWithinAt
  have hF : AEMeasurable F (volume.restrict D) := hc.aemeasurable hD
  have hJ : AEMeasurable J (volume.restrict D) := by
    have hm := ((measurable_fderiv ℝ u).comp_aemeasurable hF).prodMk
      (measurable_fderiv ℝ F).aemeasurable
    apply (mass_density_continuous.measurable.comp_aemeasurable hm).congr
    filter_upwards [ae_restrict_mem hD] with q hq
    obtain ⟨ht, I, d, N, hs, hI⟩ := hr q hq
    exact (hI.density_before_singular ht hs (hf q hq) (hreg q hq)).2
  rw [lintegral_graph_area_eq_jacobi hd hD hi hr hf hreg W,
    lintegral_graph_area_eq_jacobi hd hD hi hr hf hreg G]
  exact mass_angle_fubini hD ((hW.comp_aemeasurable hF).mul hJ.ennreal_ofReal)
    ((hG.comp_aemeasurable hF).mul hJ.ennreal_ofReal) h

end RemovableSingularityLean.OneSidedCurvature
