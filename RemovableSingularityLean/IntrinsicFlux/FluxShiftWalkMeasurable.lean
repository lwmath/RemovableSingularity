/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalk
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of a walk through a fixed list of arcs

§5. The displacement uses the full length of each
arc before the last one, with repetitions counted. Adjacency and
positive length impose only finitely many conditions on the level.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set

variable {ι : Type} {L : ι → ℝ → ℝ} {R : ℝ → ι → ι → Prop}

theorem flux_shift_offset_measurable (hL : ∀ i, Measurable (L i)) (p : List ι) (j : ι) :
    Measurable (fun r => (p.map fun k => L k r).sum - L j r) := by
  have hm : Measurable (fun r => (p.map fun k => L k r).sum) := by
    induction p with
    | nil => exact measurable_const
    | cons i p ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (hL i).add ih
  exact hm.sub (hL j)

private theorem flux_shift_chain_measurable (hR : ∀ i j, MeasurableSet {r | R r i j})
    (p : List ι) : MeasurableSet {r | p.IsChain (R r)} := by
  induction p with
  | nil => simp
  | cons i p ih =>
    cases p with
    | nil => simp
    | cons j p =>
      simp only [List.isChain_cons_cons]
      exact (hR i j).inter ih

theorem flux_shift_walk_measurable (hL : ∀ i, Measurable (L i))
    (hR : ∀ i j, MeasurableSet {r | R r i j}) (p : List ι) (i j : ι)
    {α : Type*} [MeasurableSpace α] {r t x y : α → ℝ}
    (hr : Measurable r) (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {u | FluxShiftWalk (fun k => L k (r u)) (R (r u)) (t u) p i j (x u) (y u)} := by
  have hp : MeasurableSet {s | ∀ k ∈ p, 0 < L k s} := by
    induction p with
    | nil => simp
    | cons k p ih =>
      simp only [List.forall_mem_cons]
      exact (measurableSet_lt measurable_const (hL k)).inter ih
  have hi : MeasurableSet {u | x u ∈ Ioo 0 (L i (r u))} :=
    (measurableSet_lt measurable_const hx).inter (measurableSet_lt hx ((hL i).comp hr))
  have hj : MeasurableSet {u | y u ∈ Ioo 0 (L j (r u))} :=
    (measurableSet_lt measurable_const hy).inter (measurableSet_lt hy ((hL j).comp hr))
  have he := measurableSet_eq_fun (hx.add ht) (((flux_shift_offset_measurable hL p j).comp hr).add hy)
  have hc := (flux_shift_chain_measurable hR p).preimage hr
  exact (MeasurableSet.const (p.head? = some i)).inter
    ((MeasurableSet.const (p.getLast? = some j)).inter
      (hc.inter ((hp.preimage hr).inter (hi.inter (hj.inter he)))))

end RemovableSingularityLean.IntrinsicFlux
