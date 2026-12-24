/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCoefficients
import Mathlib.Tactic.Linarith

/-!
# A common bound for the derivative in the bias integral

§6. Both coefficients are nonnegative and their
sum is bounded by one almost everywhere. Only noncentral
log height derivatives enter the bound.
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

theorem band_differential_bound (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s)
    (ha : Set.InjOn a s) (h0 : a i = 0)
    {V D : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ y ∈ s, ‖V y‖ ≤ C) (hd : ∀ y ∈ s, y ≠ i → θ * ‖D y‖ ≤ C) :
    ∀ᵐ u ∂biasMeasure, ‖bandDifferential k θ s i a m T V D u‖ ≤ C := by
  filter_upwards [band_coefficients hk hint hs hone hθ ht hn hm hi ha h0] with u hu
  let r := fun y => entryTime 0 (a y) u
  have hr : r i = 0 := by rw [show r i = entryTime 0 (a i) u from rfl,h0,entryTime_self]
  have hp (y) (hy : y ∈ s) (h : y ≠ i) : 0 < r y :=
    entryTime_pos (fun h' => h (ha hy hi (h'.trans h0.symm))) u
  have hH := (band_interior_bound hk hint hs hone hθ ht hm hi hr hn hv).2
  have hA := band_boundary_norm hk hint hn hm hi hr hp (T := T) (θ := θ) (D := D)
    (C := C / θ) (fun y hy h => (le_div_iff₀' hθ).mpr (hd y hy h))
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_smul,Real.norm_of_nonneg hθ.le]
  refine (add_le_add hH (mul_le_mul_of_nonneg_left hA hθ.le)).trans ?_
  rw [mul_left_comm θ,mul_div_cancel₀ _ hθ.ne',← add_mul]
  exact mul_le_of_le_one_left hC hu.2.2.2

end RemovableSingularityLean.Weights
