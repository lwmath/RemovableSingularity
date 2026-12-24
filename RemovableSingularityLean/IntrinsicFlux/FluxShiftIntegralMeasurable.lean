/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Measurability and locality of the arclength integral

§5. Integrate with radius and starting point as
independent parameters, then substitute the measured radius.
Only values at available targets enter the integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped Real ENNReal

theorem flux_shift_integral_measurable {μ : Measure E3} {s : E3 → ℝ}
    (hs : AEMeasurable s μ) {R : ℝ → E3 → E3 → Prop} (hm : FluxShiftMap R)
    {h : E3 → ℝ≥0∞} (hh : Measurable h) :
    AEMeasurable (fluxShiftIntegral R s h) μ := by
  let I := {z : (ℝ × E3) × ℝ | z.2 ∈ Ioc 0 (2*π*z.1.1)}
  let W := (fluxShiftDomain R).indicator (h ∘ fluxShiftPoint R)
  let F := I.indicator (fun z => W (z.2,z.1.2))
  have hi : MeasurableSet I :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul measurable_fst.fst))
  have hw : Measurable W := (hh.comp hm.2.1).indicator hm.1
  have hf : Measurable F := (hw.comp (measurable_snd.prodMk measurable_fst.snd)).indicator hi
  have he : fluxShiftIntegral R s h = (fun q => ∫⁻ t, F (q,t)) ∘ (fun x => (s x,x)) := by
    funext x
    rw [fluxShiftIntegral,← lintegral_indicator measurableSet_Ioc,Function.comp_apply]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Ioc 0 (2*π*s x)
    · exact (indicator_of_mem ht _).trans
        (indicator_of_mem (show ((s x,x),t) ∈ I from ht) (fun z => W (z.2,z.1.2))).symm
    exact (indicator_of_notMem ht _).trans
      (indicator_of_notMem (show ((s x,x),t) ∉ I from ht) (fun z => W (z.2,z.1.2))).symm
  rw [he]
  exact hf.lintegral_prod_right'.comp_aemeasurable (hs.prodMk measurable_id.aemeasurable)

theorem flux_shift_integral_congr {s : E3 → ℝ} {R : ℝ → E3 → E3 → Prop}
    (hm : FluxShiftMap R) {u v : E3 → ℝ≥0∞} {x : E3}
    (h : ∀ t y, R t x y → u y = v y) :
    fluxShiftIntegral R s u x = fluxShiftIntegral R s v x := by
  apply lintegral_congr
  intro t
  change (fluxShiftDomain R).indicator (u ∘ fluxShiftPoint R) (t,x) =
    (fluxShiftDomain R).indicator (v ∘ fluxShiftPoint R) (t,x)
  by_cases ht : (t,x) ∈ fluxShiftDomain R
  · rw [indicator_of_mem ht,indicator_of_mem ht]
    exact h t _ ((hm.2.2.1 _ _ _).mpr ⟨ht,rfl⟩)
  rw [indicator_of_notMem ht,indicator_of_notMem ht]

end RemovableSingularityLean.IntrinsicFlux
