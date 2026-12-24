/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAveragedCoefficients
import RemovableSingularityLean.Weights.BandJumpMoment

/-!
# The boundary moments

§6 for every field with values in a real normed space.
The estimate covers vanishing total jump and the norm obtained
after applying a fixed linear map to the field.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m r : ℝ → ℝ} {a : ℝ → ℝ}

theorem band_averaged_moment (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s)
    (ha : Set.InjOn a s) (h0 : a i = 0)
    (D : ℝ → E) :
    let A := ∫ u, bandA k θ s i a m T (fun _ => (1:ℝ)) u ∂biasMeasure
    let Y := ∫ u, bandA k θ s i a m T D u ∂biasMeasure
    let B₂ := ∫ u, bandA k θ s i a m T (fun y => ‖D y‖ ^ 2) u ∂biasMeasure
    ‖Y‖ ^ 2 ≤ A * B₂ ∧ A * B₂ ≤ B₂ := by
  obtain ⟨_,hH,_,_,h⟩ := band_averaged_coefficients hk hint hs hone hθ ht hn hm hi ha h0
  refine band_jump_moment (band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 D).2
    (band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 (fun _ => (1:ℝ))).2
    (band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 (fun y => ‖D y‖ ^ 2)).2
    (Eventually.of_forall fun u => ?_) ((le_add_of_nonneg_left hH).trans h)
  let r := fun y => entryTime 0 (a y) u
  have hr : r i = 0 := by simp only [r,h0,entryTime_self]
  have hp (y) (hy : y ∈ s) (h : y ≠ i) : 0 < r y :=
    entryTime_pos (fun h' => h (ha hy hi (h'.trans h0.symm))) u
  refine ⟨band_boundary_nonneg hk hint hn hm hi hr hp,?_,
    band_boundary_sq hk hint hn hm hi hr hp D⟩
  simp only [bandA,bandBoundary,smul_eq_mul]
  refine sum_nonneg fun y hy => ?_
  obtain ⟨hy',hne,_⟩ := mem_filter.mp hy
  exact mul_nonneg (band_jump_nonneg hk hint hn hm hi hr hp hy' hne) (sq_nonneg _)

end RemovableSingularityLean.Weights
