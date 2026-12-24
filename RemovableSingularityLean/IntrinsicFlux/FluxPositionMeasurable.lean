/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalDirection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Terminal position as a function of angle

§5. Restrict the position map to the open
strip before composing with the graph of the upper semicontinuous
last minimizing time.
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

theorem flux_position_measurable {S : Set E3} {A : Q → E3 × E3} {T : ℝ → ℝ} {d δ : ℝ}
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (hm : UpperSemicontinuousOn T (Ioc (-π) π))
    (ht : ∀ θ ∈ Ioc (-π) π, T θ ∈ Ioo 0 (2*d)) :
    (∀ θ ∈ Ioc (-π) π, ContinuousAt (fun z => (A z).1) (T θ,θ)) ∧
    Measurable ((Ioc (-π) π).domRestrict (fun θ => (A (T θ,θ)).1)) := by
  let I := Ioc (-π) π
  let D := {q : Q | q.1 ∈ Ioo (-δ) (2*d)}
  let X := fun q => (A q).1
  let Z : I → Q := fun θ => (T θ,θ)
  have hT : Measurable (I.domRestrict T) := (upperSemicontinuousOn_iff_restrict.mpr hm).measurable
  have hZ : Measurable Z := hT.prodMk measurable_subtype_coe
  have hZD (θ : I) : Z θ ∈ D := by
    have h := ht θ θ.property
    exact ⟨(neg_lt_zero.mpr hδ).trans h.1,h.2⟩
  have hc : ContinuousOn X D := fun q hq =>
    (hA.position hq q.2).1.continuousAt.continuousWithinAt
  exact ⟨fun θ hθ => (hA.position (hZD ⟨θ,hθ⟩) θ).1.continuousAt,
    (continuousOn_iff_continuous_domRestrict.mp hc).measurable.comp (hZ.codRestrict hZD)⟩

end RemovableSingularityLean.IntrinsicFlux
