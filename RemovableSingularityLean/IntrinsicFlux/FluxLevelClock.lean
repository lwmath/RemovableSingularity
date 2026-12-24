/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable arclength coordinates across levels

§5. Integrate the angular speed over a variable interval
and use the identity outside the radial strip. For the inverse, each
open lower ray pulls back to a comparison with the forward coordinate.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory

local notation "Q" => ℝ × ℝ

theorem flux_level_clock (A : Q → E3 × E3) (l d ε : ℝ) (a : ℝ → ℝ ≃o ℝ)
    (ha : ∀ r u : ℝ, a r u = if r-l ∈ Ioo 0 (2*d) then
      ∫ t in (0:ℝ)..u, fluxPolarDensity A (r-l, ε*t) else u) :
    Measurable (fun p : Q => a p.1 p.2) ∧ Measurable (fun p : Q => (a p.1).symm p.2) := by
  let G := fun z : Q × ℝ => fluxPolarDensity A (z.1.1-l,ε*z.2)
  have hj : Measurable (fluxPolarDensity A) :=
    (measurable_fderiv_apply_const ℝ (fun q => (A q).1) (0,1)).norm
  have hG : Measurable G :=
    hj.comp (((measurable_fst.fst).sub measurable_const).prodMk (measurable_const.mul measurable_snd))
  have hJ (u v : Q → ℝ) (hu : Measurable u) (hv : Measurable v) :
      Measurable (fun p : Q => ∫ t in Ioc (u p) (v p), G (p,t)) := by
    let B := {z : Q × ℝ | u z.1 < z.2 ∧ z.2 ≤ v z.1}
    have hB : MeasurableSet B :=
      (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hv.comp measurable_fst))
    have hi : Measurable (fun p : Q => ∫ t : ℝ, B.indicator G (p,t)) :=
      (hG.indicator hB).stronglyMeasurable.integral_prod_right'.measurable
    simp_rw [← integral_indicator measurableSet_Ioc]
    exact hi
  have h : Measurable (fun p : Q => a p.1 p.2) := by
    simp_rw [ha]
    have hm : MeasurableSet {p : Q | p.1-l ∈ Ioo 0 (2*d)} :=
      measurableSet_Ioo.preimage (measurable_fst.sub measurable_const)
    refine Measurable.ite hm ?_ measurable_snd
    exact (hJ (fun _ => 0) Prod.snd measurable_const measurable_snd).sub
      (hJ Prod.snd (fun _ => 0) measurable_snd measurable_const)
  refine ⟨h,measurable_of_Iio fun x => ?_⟩
  have hx : Measurable (fun p : Q => a p.1 x) := h.comp (measurable_fst.prodMk measurable_const)
  simp only [preimage,mem_Iio,OrderIso.symm_apply_lt]
  exact measurableSet_lt measurable_snd hx

end RemovableSingularityLean.IntrinsicFlux
