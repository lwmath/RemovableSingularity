/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEntryDerivative
import RemovableSingularityLean.OrderedLine.PerturbLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid

/-!
# Continuity of a jump with a fixed set of earlier entries

§6. Both arguments of the cumulative kernel are continuous
because the mass already present and the entry radius are positive.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset Filter Real MeasureTheory OrderedLine

theorem band_jump_limit {X : Type*} [TopologicalSpace X] {x : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} {k : ℝ → ℝ} {s : Finset ℝ} {r b : X → ℝ} {m : ℝ → X → ℝ} {D : X → E}
    (hint : Integrable k) (hθ : 0 < θ) (hr : ContinuousAt r x) (hr0 : 0 < r x)
    (hb : ContinuousAt b x) (hb0 : 0 < b x) (hm : ∀ y ∈ s, 0 < m y x)
    (hc : ∀ y ∈ s, ContinuousAt (m y) x) (hd : ContinuousAt D x) (hs : s.Nonempty) :
    ContinuousAt (fun z => bandJump k θ (∑ y ∈ s, m y z) (b z) (r z) • D z) x := by
  have hσ : ContinuousAt (fun z => ∑ y ∈ s, m y z) x :=
    tendsto_finsetSum s fun y hy => (hc y hy).tendsto
  have hσ0 := sum_pos hm hs
  have ht := hr.rpow_const (Or.inr hθ.le)
  have ht0 := rpow_pos_of_pos hr0 θ
  have h₁ := ((hσ.mul ht).log (mul_pos hσ0 ht0).ne').neg
  have h₂ := (((hσ.add hb).mul ht).log (mul_pos (add_pos hσ0 hb0) ht0).ne').neg
  have hk := continuous_cumulative hint
  exact ((hk.continuousAt.comp h₁).sub (hk.continuousAt.comp h₂)).smul hd

end RemovableSingularityLean.Weights
