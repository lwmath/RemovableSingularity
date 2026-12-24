/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import RemovableSingularityLean.IntrinsicFlux.FluxPolarGradient
import RemovableSingularityLean.IntrinsicFlux.FluxGradientMeasurable
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The surface energy in geodesic coordinates

§5. Pull back the full energy, then
slice the null set for the derivative comparison in the angular variable.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ


theorem flux_energy_ae {S : Set E3} {d δ : ℝ} {A : Q → E3 × E3} {f : E3 → ℝ} {J : Set Q}
    (hs : embedded_surface S) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (hm : MeasurableSet J) (hsub : J ⊆ Ioo 0 (2*d) ×ˢ Ioc (-π) π)
    (hj : ∀ q ∈ J, let L := fderiv ℝ (fun y => (A y).1) q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧ 0 < ⟪L (0,1), L (0,1)⟫)
    (hf : LocallyLipschitzOn S f)
    (hreg : ∀ q ∈ J, ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
      ∀ᶠ y in 𝓝[S] (A q).1, (A (G y)).1 = y) :
    AEMeasurable (fun q => fluxEnergy S f (A q).1) (volume.restrict J) ∧
      ∀ᵐ θ : ℝ, ∀ᵐ t : ℝ, (t,θ) ∈ J →
        |deriv (fun r => f (A (r,θ)).1) t| ≤ ‖gapBaseGradient S f (A (t,θ)).1‖ := by
  let X := fun q => (A q).1
  have hd := flux_polar_gradient hs hδ hA hm hsub hf hreg
  constructor
  · have hg := flux_gradient_measurable hs hδ hA hm hsub hj (f := f) (hd.mono fun _ h => h.1)
    have ht (q) (h : q ∈ J) : q.1 ∈ Ioo (-δ) (2*d) :=
      ⟨(neg_lt_zero.mpr hδ).trans (hsub h).1.1,(hsub h).1.2⟩
    have hc : ContinuousOn X J :=
      fun q h => (hA _ (ht q h) q.2).2.continuousAt.fst.continuousWithinAt
    have hi : MapsTo X J S := fun q h => (hA _ (ht q h) q.2).1.1
    have hb : ContinuousOn (fun q => (1 + gapBaseCurvature S (X q) ^ 2) * f (X q) ^ 2) J :=
      (continuousOn_const.add (((RemovalCriteria.continuousOn_gapBaseCurvature hs).comp hc hi).pow 2)).mul
        ((hf.continuousOn.comp hc hi).pow 2)
    exact ((hg.pow_const 2).add (hb.aemeasurable hm)).ennreal_ofReal
  have h : ∀ᵐ q ∂(volume.prod volume : Measure Q), q ∈ J →
      |deriv (fun r => f (A (r,q.2)).1) q.1| ≤ ‖gapBaseGradient S f (A q).1‖ :=
    (ae_restrict_iff' hm).mp (hd.mono fun _ h => h.2)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

end RemovableSingularityLean.IntrinsicFlux
