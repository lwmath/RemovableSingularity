/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVArea
public import RemovableSingularityLean.IntrinsicFlux.FluxHalfMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Averaging half-chords over the disk

§5. The Jacobian of each fixed-time map is bounded below.
Apply this both to the exceptional set in Rademacher's theorem and
to the energy, then interchange time and the starting point.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure Plane
local notation "D" => fderiv ℝ

attribute [local instance] sv_plane_haar

theorem flux_half_slices {R : ℝ} {z : Plane} {f : Plane → ℝ} {L : ℝ≥0}
    (hz : z ∈ ball 0 R) (hf : LipschitzWith L f) :
    let B := ball (0:Plane) R
    let I := Ioc (0:ℝ) 1
    let w := fun x => E (‖D f x‖^2)
    (∀ᵐ x ∂(μ).restrict B, ∀ᵐ t ∂volume.restrict I,
      DifferentiableAt ℝ f (fluxHalfMap z t x)) ∧
    (∫⁻ x in B, ∫⁻ t in I, w (fluxHalfMap z t x) ∂volume ∂μ) ≤
      4 * ∫⁻ x in B, w x ∂μ := by
  intro B I w
  let ν := (μ).restrict B
  let ρ := volume.restrict I
  have hc : Continuous (Function.uncurry (fluxHalfMap z)) :=
    continuous_snd.add (continuous_fst.smul (((continuous_const.sub continuous_snd).const_smul (1/2:ℝ))))
  have ht (t : ℝ) : Measurable (fluxHalfMap z t) :=
    (hc.comp (continuous_const.prodMk continuous_id)).measurable
  have hw : Measurable w := ((measurable_fderiv ℝ f).norm.pow_const 2).ennreal_ofReal
  have hI : MeasurableSet I := measurableSet_Ioc
  constructor
  · have hd : ∀ᵐ x ∂ν, DifferentiableAt ℝ f x :=
      ae_restrict_of_ae hf.ae_differentiableAt
    have hprod : ∀ᵐ p ∂ρ.prod ν, DifferentiableAt ℝ f (fluxHalfMap z p.1 p.2) := by
      refine (Measure.ae_prod_iff_ae_ae
        (hc.measurable (measurableSet_of_differentiableAt ℝ f))).mpr ?_
      filter_upwards [ae_restrict_mem hI] with t ht'
      exact ae_of_ae_map (ht t).aemeasurable
        ((Measure.ae_smul_measure hd (4:ℝ≥0∞)).filter_mono (ae_mono (flux_half_map hz ht')))
    exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  · have hm : Measurable (fun p : Plane × ℝ => w (fluxHalfMap z p.2 p.1)) :=
      hw.comp (hc.comp continuous_swap).measurable
    rw [lintegral_lintegral_swap (f := fun x t => w (fluxHalfMap z t x)) hm.aemeasurable]
    have hb (t) (ht' : t ∈ I) : (∫⁻ x, w (fluxHalfMap z t x) ∂ν) ≤ 4 * ∫⁻ x, w x ∂ν := by
      rw [← lintegral_map hw (ht t)]
      exact (lintegral_mono' (flux_half_map hz ht') (le_refl w)).trans_eq (lintegral_smul_measure ..)
    refine (setLIntegral_mono' hI hb).trans ?_
    rw [setLIntegral_const,Real.volume_Ioc]
    simp [ν]

end RemovableSingularityLean.IntrinsicFlux
