/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPick

/-!
# Measurable mass of the selected heights

§6. Different rational thresholds may select the same
point. Add a mass only on the measurable event that it is new.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace
local notation "μ" => surfaceMeasure E3

open OrderedLine

private theorem band_image_sum {X : Type*} [MeasurableSpace X] (g : ℚ → X → ℝ)
    (w : X → ℝ → ℝ) (hg : ∀ q, Measurable (g q))
    (hw : ∀ q, Measurable (fun x => w x (g q x))) (Q : Finset ℚ) :
    Measurable (fun x => ∑ y ∈ Q.image (fun q => g q x), w x y) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q _ ih =>
    let A := {x | g q x ∈ Q.image (fun r => g r x)}
    have ha : MeasurableSet A := by
      have he : A = ⋃ r ∈ Q, {x | g r x = g q x} := by
        ext x
        simp [A,Finset.mem_image]
      rw [he]
      exact MeasurableSet.biUnion Q.countable_toSet fun r _ => measurableSet_eq_fun (hg r) (hg q)
    have he (x : X) :
        (∑ y ∈ (insert q Q).image (fun r => g r x), w x y) =
        (if x ∈ A then 0 else w x (g q x)) + ∑ y ∈ Q.image (fun r => g r x), w x y := by
      rw [Finset.image_insert]
      by_cases h : x ∈ A
      · rw [ite_eq_left h,zero_add,Finset.insert_eq_of_mem h]
      rw [ite_eq_right h,Finset.sum_insert h]
    simp_rw [he]
    exact (Measurable.ite ha measurable_const (hw q)).add ih

theorem band_pick_sum {X : Type*} [MeasurableSpace X] {p : X → E3 × E3} {u t : X → ℝ}
    (hp : Measurable p) (hu : Measurable u) (ht : Measurable t) {W : E3 → ℝ}
    (hw : Measurable W) (S : Set E3) (T : ℝ) (Q : Finset ℚ) :
    Measurable (fun x => intervalMass
      ((Q.image fun q : ℚ => bandPick S T q (p x)).filter (· ≤ T))
      (bandMass W (p x).1 (p x).2) 0 (u x) (t x)) := by
  let g := fun (q : ℚ) x => bandPick S T q (p x)
  have hg (q) : Measurable (g q) := (band_pick_measurable S T q).comp hp
  simp only [intervalMass,Finset.filter_filter,Finset.sum_filter]
  apply band_image_sum g _ hg _ Q
  intro q
  refine Measurable.ite ((measurableSet_le (hg q) measurable_const).inter
    ((measurableSet_le (measurable_const.sub (hu.mul ht)) (hg q)).inter
      (measurableSet_le (hg q) (measurable_const.add ((measurable_const.sub hu).mul ht))))) ?_
    measurable_const
  exact hw.comp (hp.fst.add (((hg q).mul hp.fst.norm).smul hp.snd))

end RemovableSingularityLean.Weights
