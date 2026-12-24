/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxEndpointFiber
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Negligible endpoint angles above vertices

§5. Each vertex has only finitely many incoming directions.
The endpoint state is injective even when the center alone does not
distinguish the two rays. Thus all angles reaching vertices in the
working region form a countable set.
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

theorem flux_vertex_null {S V Z : Set E3} {s : E3 → ℝ} {F : E3 × ℝ → E3 × E3}
    (hc : {x ∈ fluxInterface S s ∩ V | fluxVertex S s x}.Countable)
    (hf : ∀ x ∈ fluxInterface S s ∩ V, (fluxIncoming S s x).Finite)
    (hi : InjOn F (Z ×ˢ Ioc (-π) π))
    (hv : ∀ q ∈ Z ×ˢ Ioc (-π) π, (F q).2 ∈ fluxIncoming S s (F q).1)
    (he : ∀ q ∈ Z ×ˢ Ioc (-π) π, (F q).1 ∈ fluxInterface S s) :
    ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ∀ p ∈ Z, (F (p,θ)).1 ∈ V →
      ¬ fluxVertex S s (F (p,θ)).1 := by
  let W := {x ∈ fluxInterface S s ∩ V | fluxVertex S s x}
  let J := Z ×ˢ Ioc (-π) π
  let B := {q ∈ J | (F q).1 ∈ W}
  let G := ⋃ x ∈ W, (fun v => (x,v)) '' fluxIncoming S s x
  have hg : G.Countable := hc.biUnion fun x h =>
    ((hf x h.1).image (fun v => (x,v))).countable
  have hm : MapsTo F B G := by
    intro q hq
    exact mem_iUnion₂.mpr ⟨_,hq.2,_,hv q hq.1,rfl⟩
  have hb : B.Countable := hm.countable_of_injOn (hi.mono (fun _ h => h.1)) hg
  have hzero := (hb.image Prod.snd).measure_zero (volume : Measure ℝ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with θ h hθ p hp hv' hver
  exact h ⟨(p,θ),⟨⟨hp,hθ⟩,⟨he _ ⟨hp,hθ⟩,hv'⟩,hver⟩,rfl⟩

end RemovableSingularityLean.IntrinsicFlux
