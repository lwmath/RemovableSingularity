/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSlice
public import RemovableSingularityLean.IntrinsicFlux.FluxPolarError
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The divergence error on a shifted cell

§5. On the parameter domain the error agrees almost
everywhere with the polar formula. No measurability of a chosen
trace at multiple arrivals is required.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory

theorem flux_error_ae {S P : Set E3} {p : E3} {d k : ℝ} {A : Q → E3 × E3}
    (hD : IsSigmaCompact (fluxParams S P d k p A)) :
    let l := k * R S d p / 20
    let s := fluxRadius S P d k
    0 < l →
    (∀ θ ∈ Ioc (-π) π, ∃ T, T < 2*d ∧
      (∀ t ∈ Ico 0 (2*d), s (A (t,θ)).1 = l + t ↔ t ≤ T) ∧
      ∀ t ∈ Ioo 0 T, fluxError S s (A (t,θ)).1 = fluxPolarError A l (t,θ)) →
    AEMeasurable (fun q => fluxError S s (A q).1) (volume.restrict (fluxParams S P d k p A)) := by
  intro l s hl hfan
  let J := fluxParams S P d k p A
  have hm : MeasurableSet J := by
    obtain ⟨K,hK,he⟩ := hD
    unfold J
    exact he ▸ MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hw : Measurable (massAngular A) := measurable_fderiv_apply_const ℝ A (0,1)
  have he : Measurable (fluxPolarError A l) :=
    ((hw.snd.inner hw.fst).div (hw.fst.norm.pow_const 2)).sub
      (measurable_const.div (measurable_const.add measurable_fst))
  refine he.aemeasurable.congr ?_
  have hcut : J =ᵐ[volume] massBeforeCut J :=
    ae_eq_set.mpr ⟨(mass_before_cut hD).2, by
      rw [sdiff_eq_empty.mpr (show massBeforeCut J ⊆ J from fun _ h => h.1),measure_empty]⟩
  rw [Filter.EventuallyEq,ae_restrict_iff' hm]
  filter_upwards [hcut] with q hq h
  have ho : q ∈ massBeforeCut J := hq.mp h
  obtain ⟨T,hT,hstop,herr⟩ := hfan q.2 h.1.2
  have ht : q.1 ∈ Ioo l T := by
    rw [← (flux_params_slice (A := A) (P := P) (p := p) (k := k) h.1.2 hT hl hstop).2]
    exact ho
  exact (herr q.1 ⟨hl.trans ht.1,ht.2⟩).symm


end RemovableSingularityLean.IntrinsicFlux
