/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Decomposing a polar integral into shifted levels

§5. Tonelli applied to the indicator gives the
angular integral at each radial time. Translation by the shift
then puts every fan on the same level variable.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

local notation "Q" => ℝ × ℝ

theorem flux_level_fubini {I : Set Q} {W : Q → ℝ≥0∞}
    (hI : MeasurableSet I) (hw : AEMeasurable W (volume.restrict I)) (l : ℝ) :
    let g := fun r => ∫⁻ θ in {θ | (r-l,θ) ∈ I}, W (r-l,θ)
    AEMeasurable g volume ∧ (∫⁻ q in I, W q) = ∫⁻ r, g r := by
  intro g
  let F := fun t => ∫⁻ θ, I.indicator W (t,θ)
  have hm : AEMeasurable (I.indicator W) (volume.prod volume) :=
    (aemeasurable_indicator_iff hI).mpr hw
  have hF : AEMeasurable F volume := hm.lintegral_prod_right'
  have hg : g = F ∘ (· - l) := by
    funext r
    have hs : MeasurableSet {θ | (r-l,θ) ∈ I} :=
      hI.preimage (measurable_const.prodMk measurable_id)
    unfold g
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun θ => ?_
    by_cases h : (r-l,θ) ∈ I <;> simp [h]
  have hshift := measurePreserving_sub_right volume l
  rw [hg]
  refine ⟨hF.comp_quasiMeasurePreserving hshift.quasiMeasurePreserving,?_⟩
  rw [← lintegral_indicator hI,Measure.volume_eq_prod,lintegral_prod _ hm]
  exact (hshift.lintegral_comp' hF).symm

end RemovableSingularityLean.IntrinsicFlux
