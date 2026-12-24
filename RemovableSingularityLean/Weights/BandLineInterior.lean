/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCoefficients
public import RemovableSingularityLean.OrderedLine.PerturbPath
import Mathlib.Tactic.Ring

/-!
# Interior and terminal operators on the moving line

§6. Relabel each mass by its current signed coordinate.
The zero length and the terminal point have no Lebesgue mass.
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

open Finset
variable {s : Finset ℝ} {a m k : ℝ → ℝ} {θ J L T : ℝ}

private theorem line_sum {E : Type*} [AddCommMonoid E] (ha : Set.InjOn a s)
    (u : Bias) {t : ℝ} (ht : 0 ≤ t) (f : ℝ → E) :
    (∑ y ∈ s with entryTime 0 (a y) u ≤ t, f (a y)) =
      ∑ y ∈ s.image a with 0 - (u : ℝ) * t ≤ y ∧ y ≤ 0 + (1 - (u : ℝ)) * t, f y := by
  rw [sum_filter,sum_filter,sum_image ha]
  simp only [entryTime_le_iff _ _ _ ht]

theorem band_line_terminal (ha : Set.InjOn a s) (h0 : a 0 = 0)
    (m k : ℝ → ℝ) (θ : ℝ) {T : ℝ} (ht : 0 < T) (u : Bias) :
    bandTerminal k θ s a (m ∘ a) T u = residualMass (s.image a) m k θ T (a 0) u := by
  rw [h0]
  simp only [bandTerminal,Function.comp_apply,line_sum ha u ht.le]
  rfl

theorem band_line_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ha : Set.InjOn a s) (h0 : a 0 = 0)
    (m k : ℝ → ℝ) (θ T : ℝ) (V : ℝ → E) :
    (∫ u, bandH k θ s a (m ∘ a) T (V ∘ a) u ∂biasMeasure) =
      interiorAverage (s.image a) m k θ T V (a 0) := by
  rw [h0,interiorAverage, lengthRange_coe,← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [bandH,bandInterior,integral_Ioc_eq_integral_Ioo,← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have h := line_sum ha u ht.1.le (fun y => m y • V y)
  simp only [bandMean,Function.comp_apply,h,line_sum ha u ht.1.le m,smul_smul]
  unfold intervalMass
  congr 1
  ring

end RemovableSingularityLean.Weights
