/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSidePieces
public import RemovableSingularityLean.Weights.BandGateIntegral
import Mathlib.Tactic.Linarith

/-!
# The moving bias intervals of one coefficient
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric OrderedLine MeasureTheory
open scoped Topology

variable {s : Finset ℝ} {a m k : ℝ → ℝ} {y b θ T : ℝ}

@[expose] noncomputable def bandGate (y l h : ℝ) (f : ℝ → ℝ) (u : Bias) : ℝ :=
  if l < bandSideBias y u ∧ bandSideBias y u < h then f (bandSideBias y u) else 0

@[expose] noncomputable def bandSlice (l h : ℝ) (f : ℝ → ℝ) : ℝ :=
  2 * ∫ v in Ioc (max (1/4) (min (min l h) (3/4))) (max (1/4) (min h (3/4))), f v

theorem band_label_gates (ha : StrictMonoOn a s) (h0 : (0 : ℝ) ∈ s)
    (hz : a 0 = 0) (hy : y ∈ s) (hne : y ≠ 0)
    (m k : ℝ → ℝ) (θ : ℝ) (ht : 0 < T) (u : Bias) :
    let h := 1 - |a y| / T
    let f := bandSideJump a m k θ y (bandSideBase s m y)
    let g := bandSideChange s a m k θ y
    bandA k θ s 0 a m T (fun b => if b = y then (1:ℝ) else 0) u =
      bandGate y 0 h f u +
        ∑ b ∈ bandOpposite s y, bandGate y (bandMeeting a y b) h (g b) u := by
  intro h f g
  have hp : 0 < bandSideBias y u := by linarith only [(band_side_range y u).1]
  have hs : entryTime 0 (a y) u < T ↔ bandSideBias y u < h :=
    band_side_terminal ha h0 hz hy hne ht u
  unfold bandA bandBoundary
  by_cases hu : bandSideBias y u < h
  · rw [Finset.sum_eq_single_of_mem y (Finset.mem_filter.mpr ⟨hy,hne,hs.mpr hu⟩)]
    · simp only [ite_true,smul_eq_mul,mul_one,bandGate,hu,hp,and_true]
      have he := band_side_pieces ha h0 hz hy hne m k θ u
      rw [← Finset.sum_filter]
      exact he
    · intro b _ hb
      simp [hb]
  · simp only [bandGate,hu,and_false,ite_false,Finset.sum_const_zero,add_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne' : b ≠ y := by
      rintro rfl
      exact hu (hs.mp (Finset.mem_filter.mp hb).2.2)
    simp [hne']

end RemovableSingularityLean.Weights
