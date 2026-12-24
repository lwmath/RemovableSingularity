/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOrbitAverage
public import RemovableSingularityLean.IntrinsicFlux.FluxPeriodicPrimitive
public import RemovableSingularityLean.IntrinsicFlux.FluxPrimitiveMean

/-!
# The angular derivative and the zero-mean primitive

§5. Evaluation of the weighted average on a rotated
frame translates the argument of a periodic function. Its derivative
is the original covector minus its mean.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

theorem flux_orbit_add (p : Data) (s t : ℝ) :
    fluxOrbit (fluxOrbit p s) t = fluxOrbit p (s+t) :=
  Prod.ext rfl (flux_rotate_add p.2 s t)

theorem flux_orbit_continuous (p : Data) : Continuous (fluxOrbit p) :=
  flux_orbit_smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem flux_primitive_angular {A : Data → Cov} (ha : Continuous A) (p : Data) :
    (∀ s : ℝ, HasDerivAt (fun t => fluxPrimitive A (fluxOrbit p t))
      (A (fluxOrbit p s) - fluxOrbitMean A p) s) ∧
    (∫ t in (0 : ℝ)..2*π, fluxPrimitive A (fluxOrbit p t)) = 0 := by
  let f := fun t => A (fluxOrbit p t)
  have hc : Continuous f := ha.comp (flux_orbit_continuous p)
  have hp : Function.Periodic f (2*π) := fun t =>
    congrArg A (Prod.ext rfl (flux_rotate_periodic p.2 t))
  have he (s : ℝ) : fluxPrimitive A (fluxOrbit p s) =
      (2*π)⁻¹ • ∫ t in (0 : ℝ)..2*π, (t-π) • f (s+t) := by
    unfold fluxPrimitive
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [flux_orbit_add]
  constructor
  · intro s
    exact (flux_periodic_primitive hc hp s).congr_of_eventuallyEq
      (Filter.Eventually.of_forall he)
  · exact (intervalIntegral.integral_congr (fun t _ => he t)).trans (flux_primitive_mean hc hp)

theorem flux_primitive_tangent {A : Data → Cov} (ha : Continuous A)
    (ht : ∀ q ∈ fluxFrames, A q q.1.2 = 0) {p : Data} (hp : p ∈ fluxFrames) :
    fluxPrimitive A p p.1.2 = 0 ∧ fluxOrbitMean A p p.1.2 = 0 := by
  have hc : Continuous (fun t => A (fluxOrbit p t)) := ha.comp (flux_orbit_continuous p)
  have hw : Continuous (fun t => (t-π) • A (fluxOrbit p t)) :=
    (continuous_id.sub continuous_const).smul hc
  have hz (t) : A (fluxOrbit p t) p.1.2 = 0 := ht _ (flux_orbit_mem hp t)
  constructor
  · rw [fluxPrimitive,smul_apply,ContinuousLinearMap.intervalIntegral_apply
      (hw.intervalIntegrable _ _)]
    simp only [smul_apply,hz,smul_zero,intervalIntegral.integral_zero]
  · rw [fluxOrbitMean,smul_apply,ContinuousLinearMap.intervalIntegral_apply
      (hc.intervalIntegrable _ _)]
    simp only [hz,intervalIntegral.integral_zero,smul_zero]

end RemovableSingularityLean.IntrinsicFlux
