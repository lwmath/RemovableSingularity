/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonBoundaryData
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith

/-!
# Height control of the comparison disks

Evaluate a small differentiable family of continuous functions on the
closed disk and restore its constant height parameter. The resulting
heights are jointly continuous and strictly increasing in the parameter.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1

/-- Uniform bounds for the height correction and its derivative give the height estimates
for the entire comparison family, including the boundary of the disk. -/
theorem comparison_trace_height {u : ℝ → C(K, ℝ)}
    (hu : ∀ t, |t| ≤ 1 → ‖u t‖ < 1 / 4 ∧ ∃ d, HasDerivAt u d t ∧ ‖d‖ < 1 / 4) :
    let v := fun t => diskValue (u t + ContinuousMap.const K t)
    ContinuousOn (Function.uncurry v) (Icc (-1 : ℝ) 1 ×ˢ K) ∧
    (∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ K, |v s y - s| ≤ 1 / 4) ∧
    (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ K, 1 / 2 ≤ deriv (fun t => v t y) s) := by
  intro v
  have he (t : ℝ) (y : Plane) (hy : y ∈ K) : v t y = u t ⟨y, hy⟩ + t := by
    simp [v, diskValue, hy]
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContinuousOn u (Icc (-1 : ℝ) 1) := by
      intro t ht
      obtain ⟨d, hd, _⟩ := (hu t (abs_le.mpr ht)).2
      exact hd.continuousAt.continuousWithinAt
    let D := Icc (-1 : ℝ) 1 ×ˢ K
    have hu' : Continuous (fun q : D => u q.val.1) :=
      hc.comp_continuous continuous_subtype_val.fst (fun q => q.property.1)
    have hy : Continuous (fun q : D => (⟨q.val.2, q.property.2⟩ : K)) :=
      continuous_subtype_val.snd.subtype_mk _
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((hu'.eval hy).add continuous_subtype_val.fst).congr
      (fun q => (he _ _ q.property.2).symm)
  · intro s hs y hy
    rw [he s y hy, add_sub_cancel_right, ← Real.norm_eq_abs]
    exact ((u s).norm_coe_le_norm _).trans (hu s (abs_le.mpr hs)).1.le
  · intro s hs y hy
    obtain ⟨d, hd, hb⟩ := (hu s (abs_lt.mpr hs).le).2
    let z : K := ⟨y, hy⟩
    have hd' : HasDerivAt (fun t => u t z) (d z) s :=
      (ContinuousMap.evalCLM ℝ (M := ℝ) z).hasFDerivAt.comp_hasDerivAt (f := u) s hd
    have hv : HasDerivAt (fun t => v t y) (d z + 1) s :=
      (hd'.add (hasDerivAt_id' s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => he t y hy)
    rw [hv.deriv]
    have h := (d.norm_coe_le_norm z).trans_lt hb
    rw [Real.norm_eq_abs] at h
    linarith only [(abs_lt.mp h).1]

end RemovableSingularityLean.RemovalCriteria
