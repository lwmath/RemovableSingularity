/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftIntegralMeasurable
public import RemovableSingularityLean.IntrinsicFlux.FluxCurvatureShift
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Measurability of the backward curvature term

§5. The shifted positions lie on the surface.
Extend the continuous curvature by zero off the surface before
taking the time integral.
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


theorem flux_back_curvature_measurable {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {f : E3 → ℝ} (hf : ContinuousOn f S) :
    let G := fun t x y => FluxShiftRel L g B t y x
    let s := fluxRadius S P d k
    let J := fluxShiftIntegral G s (fun x => E (1 + gapBaseCurvature S x))
    AEMeasurable (fun x => (E |f x| * (J x / E (s x)))^2)
      ((surfaceMeasure E3).restrict (fluxOmega S P d k)) := by
  classical
  intro G s J
  let w := S.piecewise (fun x => 1 + gapBaseCurvature S x) (fun _ => 0)
  have hc : ContinuousOn (fun x => 1 + gapBaseCurvature S x) S :=
    continuousOn_const.add (continuousOn_gapBaseCurvature hs)
  have hw : Measurable w := hc.measurable_piecewise continuousOn_const (measurableSet_gap_surface hs)
  have hg := (flux_shift_maps hsel ha hb).2
  have he : J = fluxShiftIntegral G s (fun x => E (w x)) := by
    funext x
    apply flux_shift_integral_congr hg
    intro t y h
    have hy := (flux_shift_points ha h).1.1
    unfold w
    rw [piecewise_eq_of_mem _ _ _ hy]
  have hr := flux_shift_radius_measurable hs hsel.1 d k
  have hΩ : fluxOmega S P d k ⊆ S := fun _ h => h.1
  have hm := (hf.mono hΩ).abs.aemeasurable (μ := surfaceMeasure E3) (measurableSet_fluxOmega hs hsel.1)
  rw [he]
  exact (hm.ennreal_ofReal.mul ((flux_shift_integral_measurable hr hg hw.ennreal_ofReal).div
    hr.ennreal_ofReal)).pow_const 2

end RemovableSingularityLean.IntrinsicFlux
