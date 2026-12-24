/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftAvailable
public import RemovableSingularityLean.IntrinsicFlux.FluxMomentsCover
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Transfer of negligible sets in the interval decomposition

§5. The same exceptional radii and at most countably
many exceptional positions per arc may be discarded in any buffered
surface integral.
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

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

theorem flux_shift_radius_measurable (hs : embedded_surface S) (hP : P.Finite) (d k : ℝ) :
    AEMeasurable (fluxRadius S P d k) ((surfaceMeasure E3).restrict (fluxOmega S P d k)) := by
  let Ω := fluxOmega S P d k
  have hm : MeasurableSet Ω := measurableSet_fluxOmega hs hP
  have hsub : Ω ⊆ S := fun _ h => h.1
  have hc (p) : AEMeasurable (fluxCost S d k p) ((surfaceMeasure E3).restrict Ω) :=
    aemeasurable_const.add (((mass_distance_continuous hs p).mono hsub).aemeasurable hm)
  exact (AEMeasurable.biInf P hP.countable (fun p _ => hc p)).ennreal_toReal

theorem flux_open_ae_zero (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {w : E3 → ℝ≥0∞} (hbuf : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hw : AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k)))
    (hz : ∀ᵐ r : ℝ, ∀ i, ∀ᵐ x : ℝ, x ∈ Ioo 0 (L i r) → w (g i (r,x)) = 0) :
    ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k), w x = 0 := by
  apply (lintegral_eq_zero_iff' hw).mp
  rw [flux_open_sum ha hbuf hw]
  suffices (∫⁻ r, ∑' i, ∫⁻ x in Ioo 0 (L i r), w (g i (r,x))) = 0 by rw [this,mul_zero]
  rw [← lintegral_zero (μ := (volume : Measure ℝ))]
  apply lintegral_congr_ae
  filter_upwards [hz] with r hr
  refine tsum_eq_zero_iff.mpr fun i => ?_
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (hr i)

end RemovableSingularityLean.IntrinsicFlux
