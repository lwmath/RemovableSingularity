/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAnglePair
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable pieces for a terminal angle label

§5. An inverse angle restricted to an arc
is continuous on its domain. Keep the parameters where the angle
belongs to the half-open interval and the terminal point is the
prescribed point of the arc. The stopping time need only be measurable.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

private theorem flux_subtype_set {I : Set ℝ} (hI : MeasurableSet I) (P : ℝ → Prop)
    (h : MeasurableSet {t : I | P t}) : MeasurableSet {t ∈ I | P t} := by
  have he : {t ∈ I | P t} = ((↑) : I → ℝ) '' {t : I | P t} := by
    ext t
    exact ⟨fun h => ⟨⟨t,h.1⟩,h.2,rfl⟩,by rintro ⟨t,h,rfl⟩; exact ⟨t.property,h⟩⟩
  rw [he]
  exact (MeasurableEmbedding.subtype_coe hI).measurableSet_image' h

theorem flux_label_piece {I : Set ℝ} {γ : ℝ → E3} {g : E3 → ℝ}
    {U : Set E3} {Y : ℝ → E3} (hI : MeasurableSet I) (hc : ContinuousOn γ I)
    (hu : IsOpen U) (hg : ContinuousOn g U)
    (hy : Measurable ((Ioc (-π) π).domRestrict Y)) :
    let D := {t ∈ I | γ t ∈ U ∧ g (γ t) ∈ Ioc (-π) π ∧ Y (g (γ t)) = γ t}
    MeasurableSet D ∧ ContinuousOn (fun t => g (γ t)) D := by
  intro D
  let L := {t ∈ I | γ t ∈ U}
  have hl : MeasurableSet L := flux_subtype_set hI (fun t => γ t ∈ U)
    (hu.measurableSet.preimage (continuousOn_iff_continuous_domRestrict.mp hc).measurable)
  have hc' : ContinuousOn (fun t => g (γ t)) L :=
    hg.comp (hc.mono fun _ h => h.1) (fun _ h => h.2)
  let K := {t ∈ L | g (γ t) ∈ Ioc (-π) π}
  have hk : MeasurableSet K := flux_subtype_set hl (fun t => g (γ t) ∈ Ioc (-π) π)
    (measurableSet_Ioc.preimage (continuousOn_iff_continuous_domRestrict.mp hc').measurable)
  have he : D = {t ∈ K | Y (g (γ t)) = γ t} := by
    ext t
    simp only [D,K,L,mem_ofPred_eq,and_assoc]
  refine ⟨?_,hc'.mono (fun _ h => ⟨h.1,h.2.1⟩)⟩
  rw [he]
  apply flux_subtype_set hk
  have hα := (continuousOn_iff_continuous_domRestrict.mp
    (hc'.mono (show K ⊆ L from fun _ h => h.1))).measurable
  have hγ := (continuousOn_iff_continuous_domRestrict.mp
    (hc.mono (show K ⊆ I from fun _ h => h.1.1))).measurable
  exact measurableSet_eq_fun (hy.comp (hα.codRestrict (fun t => t.property.2))) hγ

theorem flux_label_separate {I : Set ℝ} {α β : ℝ → ℝ} {p q : E3}
    (hI : MeasurableSet I) (ha : ContinuousOn α I) (hb : ContinuousOn β I) :
    MeasurableSet {t ∈ I | (p,α t) ≠ (q,β t)} := by
  apply flux_subtype_set hI
  have hα := (continuousOn_iff_continuous_domRestrict.mp ha).measurable
  have hβ := (continuousOn_iff_continuous_domRestrict.mp hb).measurable
  exact (measurableSet_eq_fun ((measurable_const (a := p)).prodMk hα)
    ((measurable_const (a := q)).prodMk hβ)).compl

end RemovableSingularityLean.IntrinsicFlux
