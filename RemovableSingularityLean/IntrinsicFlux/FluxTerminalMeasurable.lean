/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalDirection
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Measurability of the terminal trace

§5. The upper semicontinuous terminal time gives a
measurable map into the open flow strip. At its endpoint the shifted
radius agrees with the time plus the initial offset.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped Real

local notation "Q" => ℝ × ℝ

theorem flux_terminal_measurable {S : Set E3} {s f : E3 → ℝ} {A : Q → E3 × E3}
    {l d δ : ℝ} {T : ℝ → ℝ}
    (hs : embedded_surface S) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (hl : 0 < l)
    (ht : ∀ θ ∈ Ioc (-π) π, T θ ∈ Ico (2*l) (2*d) ∧ s (A (T θ,θ)).1 = l + T θ)
    (hm : UpperSemicontinuousOn T (Ioc (-π) π)) (hf : LocallyLipschitzOn S f) :
    AEMeasurable (fun θ => fluxTerminalWeight S s f (fun q => (A q).1) (T θ,θ))
      (volume.restrict (Ioc (-π) π)) := by
  let I := Ioc (-π) π
  let D := {q : Q | q.1 ∈ Ioo (-δ) (2*d)}
  let X := fun q => (A q).1
  let Z : I → Q := fun θ => (T θ,θ)
  have hT : Measurable (I.domRestrict T) := (upperSemicontinuousOn_iff_restrict.mpr hm).measurable
  have hZ : Measurable Z := hT.prodMk measurable_subtype_coe
  have hZD (θ : I) : Z θ ∈ D := by
    have h := (ht θ θ.property).1
    exact ⟨(neg_lt_zero.mpr hδ).trans ((mul_pos zero_lt_two hl).trans_le h.1),h.2⟩
  have hc : ContinuousOn X D := fun q hq =>
    (hA.position hq q.2).1.continuousAt.continuousWithinAt
  have hY : Measurable (fun θ : I => X (Z θ)) :=
    (continuousOn_iff_continuous_domRestrict.mp hc).measurable.comp (hZ.codRestrict hZD)
  have hYS (θ : I) : X (Z θ) ∈ S := (hA _ (hZD θ) θ).1.1
  have hF := (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn).measurable.comp
    (hY.codRestrict hYS)
  have hK := (continuousOn_iff_continuous_domRestrict.mp
    (RemovalCriteria.continuousOn_gapBaseCurvature hs)).measurable.comp (hY.codRestrict hYS)
  have hr : Measurable (fun θ : I => s (X (Z θ))) := by
    rw [show (fun θ : I => s (X (Z θ))) = (fun θ : I => l + T θ) from
      funext fun θ => (ht θ θ.property).2]
    exact measurable_const.add hT
  have hj := (measurable_fderiv_apply_const ℝ X (0,1)).norm.comp hZ
  exact aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    ((((hF.pow_const 2).mul hr).mul (hK.pow_const 2)).mul hj).ennreal_ofReal

end RemovableSingularityLean.IntrinsicFlux
