/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRay
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic.Positivity

/-!
# Measurable pullbacks of the low-height weights

§4. Pull back the measurable restriction of the shape
difference to the polar domain. The two height thresholds belong
to the endpoint and the energy respectively.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ


theorem tube_ray_measurable {S M : Set E3} {H f D : E3 → ℝ} {η : ℝ} (t : ℝ)
    {P : Q → E3} {J : Set Q} {j : Q → ℝ}
    (hm : M ⊆ S) (hM : MeasurableSet M) (hη : 0 < η) (hH : ContinuousOn H S)
    (hf : ContinuousOn f S) (hd : Measurable (S.domRestrict D))
    (hJ : MeasurableSet J) (hp : ContinuousOn P J) (hj : ContinuousOn j J) :
    let A := J ∩ P ⁻¹' M
    MeasurableSet A ∧
    AEMeasurable (fun q => (if H (P q) < 2 * t then (1 : ℝ≥0∞) else 0) * E (j q))
      (volume.restrict A) ∧
    AEMeasurable (fun q => tubeRayEnergy H f D t η (P q) * E (j q)) (volume.restrict A) := by
  intro A
  have ha : MeasurableSet A := by
    have he : A = ((↑) : J → Q) '' ((J.domRestrict P) ⁻¹' M) := by
      ext q
      exact ⟨fun h => ⟨⟨q,h.1⟩,h.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
    rw [he]
    exact hJ.subtype_image ((continuousOn_iff_continuous_domRestrict.mp hp).measurable hM)
  have hc : ContinuousOn P A := hp.mono inter_subset_left
  have hmap : MapsTo P A S := fun _ h => hm h.2
  let G : A → S := fun q => ⟨P q,hmap q.property⟩
  have hG : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  have hh : Measurable (fun q : A => H (P q)) :=
    (continuousOn_iff_continuous_domRestrict.mp (hH.comp hc hmap)).measurable
  have hpow : Measurable (fun q : A => f (P q) ^ (2 + η)) :=
    (continuousOn_iff_continuous_domRestrict.mp ((hf.comp hc hmap).rpow_const
      (fun _ _ => Or.inr (by positivity : 0 ≤ 2 + η)))).measurable
  have hD : Measurable (fun q : A => D (P q)) := hd.comp hG.measurable
  have hj' := ((hj.mono (show A ⊆ J from inter_subset_left)).aemeasurable
    (μ := volume) ha).ennreal_ofReal
  refine ⟨ha,AEMeasurable.mul (aemeasurable_restrict_of_measurable_subtype ha ?_) hj',
    AEMeasurable.mul (aemeasurable_restrict_of_measurable_subtype ha ?_) hj'⟩
  · exact Measurable.ite (measurableSet_lt hh measurable_const) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_lt hh measurable_const)
      ((hD.pow_const 2).add (hpow.div_const (t ^ 2))).ennreal_ofReal measurable_const


end RemovableSingularityLean.OneSidedCurvature
