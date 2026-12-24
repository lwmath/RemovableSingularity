/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftSecond
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftNormalize

/-!
# The physical arclength integral in the turn estimate

§5. The comparison only uses domination on the
target surface. No measurability of the smaller weight is needed
for this upper bound.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- Arclength integral up to one turn with zero contribution at unavailable times. -/
@[expose] noncomputable def fluxShiftIntegral (R : ℝ → E3 → E3 → Prop)
    (s : E3 → ℝ) (w : E3 → ℝ≥0∞) (x : E3) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) (2*π*s x), fluxShiftPull R s (fun _ => t) w x

theorem flux_shift_integral_le {S : Set E3} {μ : Measure E3} {s : E3 → ℝ}
    (hs : ∀ x, 0 ≤ s x) {R : ℝ → E3 → E3 → Prop} (hm : FluxShiftMap R)
    (hR : ∀ t x y, R t x y → y ∈ S)
    {w v : E3 → ℝ≥0∞} (hw : ∀ y ∈ S, w y ≤ v y) :
    (∫⁻ x, (fluxShiftIntegral R s w x / E (s x))^2 ∂μ) ≤
      E (2*π)^2 * ∫⁻ x, (fluxShiftMean R s v x)^2 ∂μ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun x => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ zero_le
  refine (flux_shift_normalize (fun t => fluxShiftPull R s (fun _ => t) w x) (hs x)).trans ?_
  refine mul_le_mul_right (lintegral_mono fun u => ?_) _
  let t := u * (2*π*s x)
  change (fluxShiftDomain R).indicator (w ∘ fluxShiftPoint R) (t,x) ≤
    (fluxShiftDomain R).indicator (v ∘ fluxShiftPoint R) (t,x)
  by_cases h : (t,x) ∈ fluxShiftDomain R
  · rw [indicator_of_mem h,indicator_of_mem h]
    exact hw _ (hR _ _ _ ((hm.2.2.1 _ _ _).mpr ⟨h,rfl⟩))
  rw [indicator_of_notMem h,indicator_of_notMem h]

end RemovableSingularityLean.IntrinsicFlux
