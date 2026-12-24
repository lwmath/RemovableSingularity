/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceEnergy

/-!
# Extension from the positive components of the comparison domain

§2. The positive locus is relatively clopen by the component
dichotomy. This preserves compact relative support when restricting a
test. Extend the logarithmic energy by zero and retain any integrable
nonnegative contribution to the cutoff energy on coincident components.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter MeasureTheory
open scoped Topology NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The locus where the absolute height is positive. -/
@[expose] def gapPositive (U : Set Space) (d : Space → Space) : Set Space :=
  U ∩ {y | 0 < ‖d y‖}

variable {U : Set Space} {d : Space → Space} {φ : Space → ℝ}

/-- The positive locus lies in the comparison domain. -/
theorem gapPositive_subset : gapPositive U d ⊆ U := inter_subset_left

variable [LocallyConnectedSpace U]

/-- Every component is entirely positive or entirely coincident. As
components are open, the positive locus is relatively clopen. -/
theorem isClopen_gapPositive
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖) :
    IsClopen ((Subtype.val : U → Space) ⁻¹' gapPositive U d) := by
  let V := (Subtype.val : U → Space) ⁻¹' gapPositive U d
  have he (x : U) : ∀ᶠ y in 𝓝 x, y ∈ V ↔ x ∈ V := by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))]
      with y hy
    simp only [V, mem_preimage, gapPositive, mem_inter_iff, mem_ofPred_eq, Subtype.coe_prop,
      true_and]
    rcases hcomp x with hz | hp
    · rw [hz y hy, hz x mem_connectedComponent]
    exact iff_of_true (hp y hy) (hp x mem_connectedComponent)
  constructor
  · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx =>
      (he x).mono fun _ h => mt h.mp hx)
  · exact isOpen_iff_mem_nhds.mpr fun x hx => (he x).mono fun _ h => h.mpr hx

/-- Relative openness and measurability of the domain give a measurable
positive locus, with no global measurability hypothesis on the displacement. -/
theorem measurableSet_gapPositive (hU : MeasurableSet U)
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖) :
    MeasurableSet (gapPositive U d) := by
  have hm := hU.subtype_image (isClopen_gapPositive hcomp).isOpen.measurableSet
  rwa [image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hy.1⟩, rfl⟩)] at hm

/-- Restricting the test to the positive components preserves its compact
relative support because the subtype inclusion is a closed embedding. -/
theorem hasCompactSupport_gapPositive
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖)
    (hc : HasCompactSupport (U.domRestrict φ)) :
    HasCompactSupport ((gapPositive U d).domRestrict φ) :=
  hc.comp_isClosedEmbedding
    (.inclusion gapPositive_subset (isClopen_gapPositive hcomp).isClosed)

/-- Near any positive point the two relative derivative domains agree. -/
theorem gapPositive_eventuallyEq
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖)
    {y : Space} (hy : y ∈ gapPositive U d) :
    gapPositive U d =ᶠ[𝓝 y] U := by
  obtain ⟨O, ho, he⟩ := isOpen_induced_iff.mp (isClopen_gapPositive hcomp).isOpen
  have hyo : y ∈ O := by
    change (⟨y, hy.1⟩ : U) ∈ (Subtype.val : U → Space) ⁻¹' O
    rw [he]
    exact hy
  filter_upwards [ho.mem_nhds hyo] with z hz
  refine ⟨fun h => h.1, fun h => ?_⟩
  change (⟨z, h⟩ : U) ∈ (Subtype.val : U → Space) ⁻¹' gapPositive U d
  rw [← he]
  exact hz

/-- On the positive locus one can take the logarithmic gradient relative
to the whole comparison domain. -/
theorem gapLogEnergy_gapPositive
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖) :
    EqOn (gapLogEnergy (gapPositive U d) d φ) (gapLogEnergy U d φ) (gapPositive U d) := by
  intro y hy
  simp only [gapLogEnergy, gapTangentialGradient, gradientWithin,
    fderivWithin_congr_set (gapPositive_eventuallyEq hcomp hy)]

/-- On the positive locus both terms of the cutoff energy are unchanged
when their relative derivatives are taken on the whole comparison domain. -/
theorem gapCutoffEnergy_gapPositive
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖) :
    EqOn (gapCutoffEnergy (gapPositive U d) d φ) (gapCutoffEnergy U d φ) (gapPositive U d) := by
  intro y hy
  simp only [gapCutoffEnergy, gapTangentialGradient, gradientWithin, gapTangentialCurvature,
    gapTangentialShape, fderivWithin_congr_set (gapPositive_eventuallyEq hcomp hy)]

local notation "S" => gapPositive U d
local notation "μ" => surfaceMeasure Space

/-- Extend the estimate from the positive components to the full domain.
The right-hand density agrees with the cutoff energy on the positive
components. On coincident components only its sign and integrability enter. -/
theorem gap_component_integral_le {K : ℝ≥0} {C : ℝ} {B : Space → ℝ}
    (hU : MeasurableSet U)
    (hcomp : ∀ x : U, (∀ y ∈ connectedComponent x, ‖d y‖ = 0) ∨
      ∀ y ∈ connectedComponent x, 0 < ‖d y‖)
    (hC : 0 ≤ C) (hφ : LipschitzOnWith K φ U) (hc : HasCompactSupport (U.domRestrict φ))
    (hpos : LipschitzOnWith K φ S → HasCompactSupport ((S).domRestrict φ) →
      IntegrableOn (gapLogEnergy S d φ) S μ ∧
        (∫ y in S, gapLogEnergy S d φ y ∂μ) ≤ C * ∫ y in S, gapCutoffEnergy S d φ y ∂μ)
    (hB : IntegrableOn B U μ) (heq : EqOn B (gapCutoffEnergy S d φ) S)
    (hB0 : ∀ y ∈ U \ S, 0 ≤ B y) :
    IntegrableOn ((S).indicator (gapLogEnergy S d φ)) U μ ∧
      (∫ y in U, (S).indicator (gapLogEnergy S d φ) y ∂μ) ≤ C * ∫ y in U, B y ∂μ := by
  have hs : S ⊆ U := gapPositive_subset
  have hm := measurableSet_gapPositive hU hcomp
  obtain ⟨hi, hle⟩ := hpos (hφ.mono hs) (hasCompactSupport_gapPositive hcomp hc)
  constructor
  · rwa [integrableOn_indicator_iff hm.nullMeasurableSet, inter_eq_self_of_subset_left hs]
  rw [setIntegral_indicator hm, inter_eq_self_of_subset_right hs]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [← setIntegral_congr_fun hm heq, ← sub_nonneg, ← setIntegral_sdiff hm hB hs]
  exact setIntegral_nonneg (hU.diff hm) hB0

end RemovableSingularityLean.LocalGeometry
