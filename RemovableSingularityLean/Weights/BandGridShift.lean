/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialMeasure
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing shifts for a weighted shell and cube decomposition

§6. For a finite measure, a finite family of disjoint
strips suffices. The choice needs no bound on the current moment.
-/

public section

namespace RemovableSingularityLean.Weights

open Set MeasureTheory

@[expose] def bandStrip (f : E3 → ℝ) (ε t : ℝ) : Set E3 :=
  {x | ∃ k : ℤ, |f x - (k + t)| ≤ ε}

theorem band_strip_measurable {f : E3 → ℝ} (hf : Measurable f) (ε t : ℝ) :
    MeasurableSet (bandStrip f ε t) := by
  have he : bandStrip f ε t = ⋃ k : ℤ, {x | |f x - (k + t)| ≤ ε} := by
    ext x
    simp [bandStrip]
  rw [he]
  exact MeasurableSet.iUnion fun _ =>
    measurableSet_le (continuous_abs.measurable.comp (hf.sub measurable_const)) measurable_const

private theorem band_strip_disjoint {f : E3 → ℝ} {ε t u : ℝ}
    (h : 2*ε < u-t) (h' : u-t < 1-2*ε) :
    Disjoint (bandStrip f ε t) (bandStrip f ε u) := by
  rw [Set.disjoint_left]
  rintro x ⟨k,hk⟩ ⟨m,hm⟩
  rcases le_or_gt k m with he|he
  · have hh : (k : ℝ) ≤ m := by exact_mod_cast he
    linarith only [h,hh,(abs_le.mp hk).2,(abs_le.mp hm).1]
  have hh : (m : ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
  linarith only [h',hh,(abs_le.mp hk).1,(abs_le.mp hm).2]

theorem band_grid_shift (ν : Measure E3) [IsFiniteMeasure ν] {f : E3 → ℝ}
    (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ico (0:ℝ) 1, ν.real (bandStrip f ε t) ≤ 6*ε * ν.real univ := by
  by_cases h : 1 ≤ 6*ε
  · exact ⟨0,left_mem_Ico.mpr zero_lt_one,(measureReal_mono (subset_univ _)).trans
      (le_mul_of_one_le_left measureReal_nonneg h)⟩
  let N := ⌊1 / (3*ε)⌋₊
  let t (i : ℕ) := 3*ε*i
  let B (i : ℕ) := bandStrip f ε (t i)
  have he : 0 < 3*ε := by positivity
  have hN : 3*ε*N ≤ 1 := (le_div_iff₀' he).mp (Nat.floor_le (by positivity))
  have hN' : 1 < 3*ε*((N:ℝ)+1) := (div_lt_iff₀' he).mp (Nat.lt_floor_add_one _)
  have hl : 1 ≤ 6*ε*N := by linarith only [hN',h]
  have hn : 0 < N := by
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,Nat.cast_zero,mul_zero] at hl
    exact (not_le_of_gt zero_lt_one) hl
  have ht (i) (hi : i ∈ Finset.range N) : 0 ≤ t i ∧ t i + 3*ε ≤ 1 := by
    have hu : (i:ℝ)+1 ≤ N := by exact_mod_cast (Finset.mem_range.mp hi : i+1 ≤ N)
    refine ⟨by unfold t;positivity,?_⟩
    unfold t
    linarith only [hN,mul_le_mul_of_nonneg_left hu he.le]
  have H (i j) (hi : i ∈ Finset.range N) (hj : j ∈ Finset.range N)
      (hij : i < j) : Disjoint (B i) (B j) := by
    have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
    apply band_strip_disjoint
    · unfold t
      linarith only [mul_le_mul_of_nonneg_left hu he.le,hε]
    linarith only [(ht i hi).1,(ht j hj).2,hε]
  have hd : Set.PairwiseDisjoint (↑(Finset.range N)) B := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact H i j hi hj h
    exact (H j i hj hi h).symm
  have hsum : ∑ i ∈ Finset.range N, ν.real (B i) ≤ ν.real univ := by
    rw [← measureReal_biUnion_finset hd (fun _ _ => band_strip_measurable hf _ _)]
    exact measureReal_mono (subset_univ _)
  by_contra! hbad
  have hlt : ∑ _i ∈ Finset.range N, 6*ε*ν.real univ < ∑ i ∈ Finset.range N, ν.real (B i) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne') ?_
    intro i hi
    exact hbad (t i) ⟨(ht i hi).1,by linarith only [(ht i hi).2,hε]⟩
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hlt
  linarith only [hlt,hsum,mul_le_mul_of_nonneg_right hl (measureReal_nonneg (μ := ν) (s := univ))]

end RemovableSingularityLean.Weights
