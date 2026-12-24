/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCorrectionCost
public import RemovableSingularityLean.IntrinsicFlux.FluxSigmaIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxRatioFinite
public import RemovableSingularityLean.IntrinsicFlux.FluxMomentsCover
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-!
# Integrated error of the radial correction

§5. Apply the two-moment bound on the same exterior
region. All remaining terms can be enlarged to the whole surface.
Only the squared inverse-radius integral incurs Cauchy–Schwarz.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem flux_correction_integral {S P : Set E3} {s f : E3 → ℝ}
    {d k L M C σ : ℝ} {D : ℝ≥0∞}
    (hs : embedded_surface S) (hP : P.Finite) (hf : ContinuousOn f S)
    (hq : ContinuousOn (fun x => f x / s x) S)
    (hp : ∀ x ∈ S, f x ≠ 0 → 0 < s x)
    (he : AEMeasurable (fluxEnergy S f) ((μ).restrict S))
    (hm : (∫⁻ x in fluxOmega S P d k, fluxMoments S s f x ∂μ) ≤
      D * ∫⁻ x in S, fluxEnergy S f x ∂μ)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C) (hσ : 0 ≤ σ) :
    let W := ∫⁻ x in S, fluxEnergy S f x ∂μ
    (∫⁻ x in fluxOmega S P d k, fluxCorrectionCost S s f L M C σ x ∂μ) ≤
      (E (4*L+M) + E M * D) * W + E C * (∫⁻ x in S, E (f x ^ 2 / s x) ∂μ) +
        E σ * (W ^ (1 / (2 : ℝ)) * (∫⁻ x in S, E ((f x / s x)^2) ∂μ) ^ (1 / (2 : ℝ))) := by
  intro W
  let Ω := fluxOmega S P d k
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hP
  have hsub : Ω ⊆ S := fun _ h => h.1
  let v := fun x => E (f x ^ 2 / s x)
  let w := fun x => E (|f x / s x| * (|f x| * gapBaseCurvature S x))
  have hv : AEMeasurable v ((μ).restrict Ω) := by
    have hc : ContinuousOn (fun x => f x ^ 2 / s x) S := by
      simp only [sq,mul_div_assoc]
      exact hf.mul hq
    exact ((hc.mono hsub).aemeasurable hΩ).ennreal_ofReal
  have hw : AEMeasurable w ((μ).restrict Ω) :=
    (((hq.abs.mul (hf.abs.mul (continuousOn_gapBaseCurvature hs))).mono hsub).aemeasurable
      hΩ).ennreal_ofReal
  have hE := he.mono_measure (Measure.restrict_mono hsub le_rfl)
  let A := E (4*L+M)
  let B := E M
  refine (setLIntegral_mono' (g := fun x => A * fluxEnergy S f x + B * fluxMoments S s f x +
    E C * v x + E σ * w x) hΩ (fun x hx =>
      flux_correction_cost hL hM hC hσ (hp x (hsub hx)))).trans ?_
  rw [lintegral_add_right' _ (hw.const_mul _),lintegral_add_right' _ (hv.const_mul _),
    lintegral_add_left' (hE.const_mul _) _,lintegral_const_mul'' A hE,
    lintegral_const_mul' B _ ENNReal.ofReal_ne_top,lintegral_const_mul'' _ hv,
    lintegral_const_mul'' _ hw,add_mul,mul_assoc]
  have hcs := flux_sigma_integral (s := s) hs hf (hq.aemeasurable (measurableSet_gap_surface hs))
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_right (lintegral_mono_set hsub) A) (mul_le_mul_right hm B))
    (mul_le_mul_right (lintegral_mono_set hsub) _))
    (mul_le_mul_right ((lintegral_mono_set hsub).trans hcs) _)


end RemovableSingularityLean.IntrinsicFlux
