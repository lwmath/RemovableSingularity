/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftHitSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalkMeasurable
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith

/-!
# Joint measurability of the crossing cost

§5. For a fixed list and terminal arc, a crossing
is detected by a walk to the midpoint of the terminal arc and a
bound on the time to its end. Sum the resulting indicators with
the weights on the same level.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal Real

local notation "Q" => ℝ × ℝ

theorem flux_hit_joint {ι : Type} [Countable ι] {L : ι → ℝ → ℝ} {R : ℝ → ι → ι → Prop}
    {w : ℝ → ι → ℝ≥0∞} (hL : ∀ i, Measurable (L i))
    (hR : ∀ i j, MeasurableSet {r | R r i j}) (hw : ∀ j, Measurable (fun r => w r j))
    (i : ι) :
    Measurable (fun z : Q => fluxShiftCost (fun j => L j z.1) (R z.1) (2*π*z.1) (w z.1) i z.2) := by
  let D := fun j p => {z : Q | FluxShiftHit (fun k => L k z.1) (R z.1) (2*π*z.1) p i j z.2}
  have hm (j p) : MeasurableSet (D j p) := by
    let d := fun z : Q => (p.map fun k => L k z.1).sum - z.2
    let m := fun z : Q => L j z.1 / 2
    have hs : Measurable (fun r => (p.map fun k => L k r).sum) := by
      simpa only [Pi.add_def,sub_add_cancel] using
        (flux_shift_offset_measurable hL p j).add (hL j)
    have hd : Measurable d := (hs.comp measurable_fst).sub measurable_snd
    have hm : Measurable m := ((hL j).comp measurable_fst).div_const 2
    have he : D j p = {z : Q | FluxShiftWalk (fun k => L k z.1) (R z.1)
        (d z - m z) p i j z.2 (m z)} ∩ {z | d z ∈ Ioo 0 (2*π*z.1)} := by
      ext z
      constructor
      · rintro ⟨hi,hj,hc,hp,hx,ht⟩
        have h := hp j (List.mem_of_getLast? hj)
        refine ⟨⟨hi,hj,hc,hp,hx,⟨half_pos h,half_lt_self h⟩,?_⟩,ht⟩
        unfold d m
        linarith only
      rintro ⟨⟨hi,hj,hc,hp,hx,_⟩,ht⟩
      exact ⟨hi,hj,hc,hp,hx,ht⟩
    rw [he]
    exact (flux_shift_walk_measurable hL hR p i j measurable_fst (hd.sub hm) measurable_snd hm).inter
      ((measurableSet_lt measurable_const hd).inter
        (measurableSet_lt hd (measurable_const.mul measurable_fst)))
  unfold fluxShiftCost
  refine Measurable.tsum fun j => Measurable.tsum fun p => ?_
  exact ((hw j).comp measurable_fst).indicator (hm j p)

end RemovableSingularityLean.IntrinsicFlux
