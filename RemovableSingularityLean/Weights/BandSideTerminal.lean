/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelAverage
public import RemovableSingularityLean.Weights.BandTerminalTerm

/-!
# Value at the terminal endpoint of a label

§6. The oriented endpoint determines a bias at which the label
enters at the final length. Summing the changes strictly before that
bias gives the terminal drop, including when two atoms enter together.
-/

public section

namespace RemovableSingularityLean.Weights

open Set OrderedLine

theorem band_side_terminal_value {s : Finset ℝ} {a m : ℝ → ℝ} {y T : ℝ}
    (ha : ∀ b ∈ s, a b = b) (h0 : (0 : ℝ) ∈ s) (hy : y ∈ s) (hne : y ≠ 0)
    (ht : 0 < T) (hu : 1 - |a y| / T ∈ Ioo (1/4 : ℝ) (3/4)) (k : ℝ → ℝ) (θ : ℝ) :
    let h := 1 - |a y| / T
    y ∈ terminalAtoms s 0 T ∧
      bandSideJump a m k θ y (bandSideBase s m y) h +
        (∑ b ∈ bandOpposite s y with bandMeeting a y b < h, bandSideChange s a m k θ y b h) =
          terminalDrop s m k θ T 0 y := by
  intro h
  let v : Bias := ⟨h, Ioo_subset_Icc_self hu⟩
  let u : Bias := ⟨bandSideBias y v, band_side_range y v⟩
  have huv : bandSideBias y u = h := by
    by_cases hpos : 0 < y <;> simp [u, v, bandSideBias, hpos]
  have hmono : StrictMonoOn a s := by
    intro b hb c hc hbc
    rwa [ha b hb, ha c hc]
  have hay : 0 < |a y| := abs_pos.mpr ((ha y hy).trans_ne hne)
  have he : entryTime 0 (a y) u = T := by
    rw [band_side_time hmono h0 (ha 0 h0) hy hne u, huv, show h = 1 - |a y| / T from rfl,
      sub_sub_cancel, div_eq_iff (div_pos hay ht).ne', mul_div_cancel₀ _ ht.ne']
  have hey : entryTime 0 y u = T := by rwa [ha y hy] at he
  refine ⟨mem_terminalAtoms.mpr ⟨hy,hne,u,hey⟩,?_⟩
  have hm : (∑ b ∈ s with entryTime 0 (a b) u < entryTime 0 (a y) u, m b) =
      terminalMass s m 0 T y := by
    rw [← entryMass_terminal s m hne hey, entryMass, preceding, add_zero, ha y hy]
    exact Finset.sum_congr (Finset.filter_congr fun b hb => by rw [ha b hb]) (fun _ _ => rfl)
  rw [← huv, ← band_side_pieces hmono h0 (ha 0 h0) hy hne m k θ u, hm, he]
  rfl

end RemovableSingularityLean.Weights
