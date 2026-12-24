/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRunning
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Logarithmic derivative of the mass in a gap

§6. The derivative of the logarithm of
the mass is the weighted mean of the logarithmic derivatives.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {ι : Type*} {s : Finset ι} {i : ι}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

@[expose] noncomputable def bandMean {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : Finset ι) (m : ι → ℝ) (V : ι → E) : E :=
  (∑ y ∈ U, m y)⁻¹ • ∑ y ∈ U, m y • V y

theorem band_mean_deriv {m : ι → X → ℝ} {V : ι → X →L[ℝ] ℝ}
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z)
    (hv : ∀ y ∈ s, HasFDerivAt (fun z => log (m y z)) (V y) x)
    {U : Finset ι} (hU : U ⊆ s) (h : i ∈ U) :
    HasFDerivAt (fun z => log (∑ y ∈ U, m y z)) (bandMean U (fun y => m y x) V) x := by
  have hd (y) (hy : y ∈ U) : HasFDerivAt (m y) (m y x • V y) x := by
    have hh := (hv y (hU hy)).exp
    rw [exp_log (hm.self_of_nhds y (hU hy))] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [hm] with z hz
    exact (exp_log (hz y (hU hy))).symm
  exact (HasFDerivAt.fun_sum hd).log (sum_pos (fun y hy => hm.self_of_nhds y (hU hy))
    ⟨i,h⟩).ne'

end RemovableSingularityLean.Weights
