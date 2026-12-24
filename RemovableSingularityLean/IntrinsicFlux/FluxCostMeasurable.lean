/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCorrectionCost
public import RemovableSingularityLean.IntrinsicFlux.FluxMomentsCover
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Measurable moments and correction cost on the exterior

§5. The divergence error is needed
only on the union of the contributing images. Off this union the
test vanishes wherever the exterior integral is taken.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "dA" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

theorem flux_cost_measurable {S P Y : Set E3} {d k : ℝ} {f : E3 → ℝ}
    (hs : embedded_surface S) (hP : P.Finite) (hf : ContinuousOn f S)
    (hy : MeasurableSet Y) (hcov : ∀ x ∈ fluxOmega S P d k, f x ≠ 0 → x ∈ Y)
    (hu : AEMeasurable (fluxError S (fluxRadius S P d k)) ((dA).restrict Y)) :
    let s := fluxRadius S P d k
    let ν := (dA).restrict (fluxOmega S P d k)
    AEMeasurable (fluxMoments S s f) ν ∧
    ∀ L M C σ : ℝ, AEMeasurable (fluxCorrectionCost S s f L M C σ) ν := by
  intro s ν
  let Ω := fluxOmega S P d k
  have hm : MeasurableSet Ω := measurableSet_fluxOmega hs hP
  have hsub : Ω ⊆ S := fun _ h => h.1
  have hr : AEMeasurable s ν := by
    have hc (p) : AEMeasurable (fluxCost S d k p) ν :=
      aemeasurable_const.add (((mass_distance_continuous hs p).mono hsub).aemeasurable hm)
    exact (AEMeasurable.biInf P hP.countable (fun p _ => hc p)).ennreal_toReal
  have ha := ((continuousOn_gapBaseCurvature hs).mono hsub).aemeasurable (μ := dA) hm
  have hf' := ((hf.mono hsub).aemeasurable (μ := dA) hm).pow_const 2
  let u := hu.mk (fluxError S s)
  have he : ∀ᵐ x ∂ν, f x = 0 ∨ fluxError S s x = u x := by
    rw [show ν = (dA).restrict Ω from rfl,ae_restrict_iff' hm]
    filter_upwards [(ae_restrict_iff' hy).mp hu.ae_eq_mk] with x hx h
    exact or_iff_not_imp_left.mpr fun hn => hx (hcov x h hn)
  have hu' : AEMeasurable u ν := hu.measurable_mk.aemeasurable
  have huabs : AEMeasurable (fun x => |u x|) ν := by
    simpa only [Real.norm_eq_abs] using hu'.norm
  constructor
  · refine (hf'.mul ((huabs.div hr).add (hu'.pow_const 2))).ennreal_ofReal.congr ?_
    filter_upwards [he] with x hx
    rcases hx with hz|hz <;> simp [fluxMoments,hz]
  intro L M C σ
  have h₁ := (ha.pow_const 2).add ha
  have h₂ := huabs.mul ((aemeasurable_const (b := 2*M)).mul ha)
  have h₃ := ((aemeasurable_const (b := C)).add ((aemeasurable_const (b := σ)).mul ha)).div hr
  have h₄ := (((aemeasurable_const (b := 2*L)).mul h₁).add h₂).add h₃
  refine (hf'.mul h₄).ennreal_ofReal.congr ?_
  filter_upwards [he] with x hx
  rcases hx with hz|hz <;> simp [fluxCorrectionCost,hz]


end RemovableSingularityLean.IntrinsicFlux
