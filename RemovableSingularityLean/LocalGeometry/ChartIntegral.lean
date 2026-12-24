/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals under the chart area formula

§2. This measure-theoretic step uses a pushforward
identity and a pointwise density formula on the same patch. The chart and
its inverse need only be measurable on the regions where they are used.
-/

public section

open MeasureTheory

namespace RemovableSingularityLean.LocalGeometry

/-- Transfer integrability and the energy from the manifold to its coordinates
using the area density `J` on a measurable patch. -/
theorem chart_integral_transfer {N : Type*} [EMetricSpace N] [MeasurableSpace N] [BorelSpace N]
    {e : OpenPartialHomeomorph N E3} {A : Set E3} {J D : E3 → ℝ} {d : N → ℝ}
    (hA : MeasurableSet A) (htarget : A ⊆ e.target) (hpos : ∀ y ∈ A, 0 < J y)
    (hc : ContinuousOn J A) (hD : ContinuousOn D A)
    (heq : ∀ y ∈ A, D y = J y * d (e.symm y))
    (hm : Measure.map e ((surfaceMeasure N).restrict (e.symm '' A)) =
      ((surfaceMeasure E3).restrict A).withDensity (fun y => ENNReal.ofReal (J y)))
    (hd : IntegrableOn d (e.symm '' A) (surfaceMeasure N)) :
    IntegrableOn D A (surfaceMeasure E3) ∧
      (∫ y in A, D y ∂surfaceMeasure E3) = ∫ x in e.symm '' A, d x ∂surfaceMeasure N := by
  let μ := (surfaceMeasure N).restrict (e.symm '' A)
  let ν := (surfaceMeasure E3).restrict A
  let f := fun y => ENNReal.ofReal (J y)
  let g := d ∘ e.symm
  have hmap : Measure.map e μ = ν.withDensity f := hm
  have hs : e.symm '' A ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (htarget hy)
  have he : AEMeasurable e μ :=
    (e.continuousOn.aemeasurable (μ := surfaceMeasure N) e.open_source.measurableSet).mono_measure
      (Measure.restrict_mono hs le_rfl)
  have hg : AEStronglyMeasurable g (Measure.map e μ) := by
    have hg' : ContinuousOn g A := by
      refine (hD.div hc (fun y hy => (hpos y hy).ne')).congr ?_
      intro y hy
      exact (eq_div_iff (hpos y hy).ne').mpr ((mul_comm _ _).trans (heq y hy).symm)
    rw [hmap]
    exact (hg'.aestronglyMeasurable hA).mono_ac (withDensity_absolutelyContinuous _ _)
  have hgd : (g ∘ e) =ᵐ[μ] d := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs
      (ae_restrict_mem (μ := surfaceMeasure N) e.open_source.measurableSet)] with x hx
    exact congrArg d (e.left_inv hx)
  have hf : AEMeasurable f ν := (hc.aemeasurable hA).ennreal_ofReal
  have hfin : ∀ᵐ y ∂ν, f y < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hDg : D =ᵐ[ν] (fun y => (f y).toReal • g y) := by
    filter_upwards [ae_restrict_mem (μ := surfaceMeasure E3) hA] with y hy
    rw [heq y hy, smul_eq_mul, show (f y).toReal = J y from
      ENNReal.toReal_ofReal (hpos y hy).le]
    rfl
  constructor
  · have hi : Integrable g (Measure.map e μ) :=
      (integrable_map_measure hg he).mpr ((integrable_congr hgd).mpr hd)
    rw [hmap] at hi
    exact (integrable_congr hDg).mpr
      ((integrable_withDensity_iff_integrable_smul₀' hf hfin).mp hi)
  · calc
      _ = ∫ y, (f y).toReal • g y ∂ν := integral_congr_ae hDg
      _ = ∫ y, g y ∂ν.withDensity f :=
        (integral_withDensity_eq_integral_toReal_smul₀ hf hfin g).symm
      _ = ∫ y, g y ∂Measure.map e μ := by rw [hmap]
      _ = ∫ x, g (e x) ∂μ := integral_map he hg
      _ = _ := integral_congr_ae hgd

end RemovableSingularityLean.LocalGeometry
