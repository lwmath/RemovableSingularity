/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftSigned
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measurable pairings at a prescribed fraction of a turn

§5. The pairing takes the weight at the initial
position and the velocity at the translated position. Its two spatial
arguments can be exchanged for the backward displacement.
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

/-- Pair the initial and translated positions and divide by their common radius. -/
@[expose] noncomputable def fluxShiftPairing (R : ℝ → E3 → E3 → Prop) (s : E3 → ℝ)
    (Φ : E3 → E3 → ℝ) (u : ℝ) (x : E3) : ℝ :=
  (fluxShiftDomain R).indicator (fun z => Φ z.2 (fluxShiftPoint R z)) (u*(2*π*s x),x) / s x

theorem flux_shift_pairing {R : ℝ → E3 → E3 → Prop} (hm : FluxShiftMap R)
    {μ : Measure E3} {s : E3 → ℝ} (hs : AEMeasurable s μ)
    {Φ : E3 → E3 → ℝ} (hΦ : Measurable (Function.uncurry Φ)) :
    let Y := fluxShiftPairing R s Φ
    (∀ u, AEMeasurable (Y u) μ) ∧
    AEMeasurable (fun z : E3 × ℝ => Y z.2 z.1) (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) ∧
    (∀ u x, Y u x ≠ 0 → ∃ y, R (u*(2*π*s x)) x y ∧ Φ x y ≠ 0) ∧
    (∀ u x y, R (u*(2*π*s x)) x y → Y u x = Φ x y / s x) := by
  intro Y
  have hw : Measurable ((fluxShiftDomain R).indicator (fun z => Φ z.2 (fluxShiftPoint R z))) :=
    (hΦ.comp (measurable_snd.prodMk hm.2.1)).indicator hm.1
  have he (u x y) (h : R (u*(2*π*s x)) x y) : Y u x = Φ x y / s x := by
    obtain ⟨hd,hx⟩ := (hm.2.2.1 _ _ _).mp h
    unfold Y fluxShiftPairing
    rw [indicator_of_mem hd,hx]
  refine ⟨fun u => ?_,?_,?_,he⟩
  · have ht : AEMeasurable (fun x => u*(2*π*s x)) μ :=
      aemeasurable_const.mul (aemeasurable_const.mul hs)
    exact (hw.comp_aemeasurable (ht.prodMk measurable_id.aemeasurable)).div hs
  · have ht : AEMeasurable (fun z : E3 × ℝ => z.2*(2*π*s z.1))
        (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) :=
      measurable_snd.aemeasurable.mul (aemeasurable_const.mul hs.comp_fst)
    exact (hw.comp_aemeasurable (ht.prodMk measurable_fst.aemeasurable)).div hs.comp_fst
  intro u x h
  by_cases hd : (u*(2*π*s x),x) ∈ fluxShiftDomain R
  · obtain ⟨y,hy⟩ := hd
    refine ⟨y,hy,?_⟩
    intro hz
    exact h (by rw [he _ _ _ hy,hz,zero_div])
  exact (h (by unfold Y fluxShiftPairing; rw [indicator_of_notMem hd,zero_div])).elim

end RemovableSingularityLean.IntrinsicFlux
