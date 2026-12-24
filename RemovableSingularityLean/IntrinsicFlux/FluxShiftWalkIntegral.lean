/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalkMeasurable
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftPieces
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith

/-!
# Integral bound for a translation through finitely many corners

§5. The pieces are indexed by all finite lists of arcs
and both endpoint labels. The forward and backward uniqueness of a
walk give disjointness in the source and target coordinates, even
when a walk traverses the same circuit several times.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

theorem flux_shift_walk_integral {ι : Type} [Countable ι] {L : ι → ℝ} {R : ι → ι → Prop}
    (h₁ : ∀ i j k, R i j → R i k → j = k) (h₂ : ∀ i j k, R i k → R j k → i = j)
    (t : ℝ) (f w : ι → ℝ → ℝ≥0∞)
    (hcov : ∀ i, ∀ᵐ x : ℝ, x ∈ Ioo 0 (L i) → f i x ≠ 0 →
      ∃ p j y, FluxShiftWalk L R t p i j x y)
    (he : ∀ p i j x y, FluxShiftWalk L R t p i j x y → f i x = w j y) :
    (∑' i, ∫⁻ x in Ioo 0 (L i), f i x) ≤ ∑' i, ∫⁻ x in Ioo 0 (L i), w i x := by
  let i := fun n : List ι × ι × ι => n.2.1
  let j := fun n : List ι × ι × ι => n.2.2
  let c := fun n : List ι × ι × ι => t - ((n.1.map L).sum - L (j n))
  let D := fun n : List ι × ι × ι => {x | FluxShiftWalk L R t n.1 (i n) (j n) x (x + c n)}
  have hD (n) : MeasurableSet (D n) :=
    flux_shift_walk_measurable (L := fun k _ => L k) (R := fun _ => R)
      (fun _ => measurable_const) (fun _ _ => MeasurableSet.const _) n.1 (i n) (j n)
      (r := id) (t := fun _ => t) (x := id) (y := fun x => x + c n)
      measurable_id measurable_const measurable_id (measurable_id.add measurable_const)
  have hw (n) {x} (hx : x ∈ D n) : FluxShiftWalk L R t n.1 (i n) (j n) x (x + c n) := hx
  refine flux_shift_pieces (i := i) (j := j) (c := c) (fun _ => measurableSet_Ioo)
    hD ?_ ?_ ?_ ?_ f w ?_ (fun n x hx => he _ _ _ _ _ (hw n hx))
  · exact fun n _ hx => (hw n hx).2.2.2.2.1
  · rintro n _ ⟨x,hx,rfl⟩
    exact (hw n hx).2.2.2.2.2.1
  · intro n m hne hi
    refine disjoint_left.mpr fun x hx hx' => ?_
    have hm := hw m hx'
    rw [← hi] at hm
    obtain ⟨hp,hj,_⟩ := flux_shift_walk_forward h₁ (hw n hx) hm
    exact hne (Prod.ext hp (Prod.ext hi hj))
  · intro n m hne hj
    refine disjoint_left.mpr ?_
    rintro y ⟨x,hx,rfl⟩ ⟨z,hz,hy⟩
    have hm := hw m hz
    change z + c m = x + c n at hy
    rw [← hj,hy] at hm
    obtain ⟨hp,hi,_⟩ := flux_shift_walk_backward h₂ (hw n hx) hm
    exact hne (Prod.ext hp (Prod.ext hi hj))
  intro k
  filter_upwards [hcov k] with x h
  intro hx hf
  obtain ⟨p,l,y,hy⟩ := h hx hf
  refine ⟨(p,k,l),rfl,?_⟩
  have heq : x + c (p,k,l) = y := by
    change x + (t - ((p.map L).sum - L l)) = y
    linarith only [hy.2.2.2.2.2.2]
  change FluxShiftWalk L R t p k l x (x + c (p,k,l))
  rwa [heq]

end RemovableSingularityLean.IntrinsicFlux
