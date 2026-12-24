/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallLift
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Summing the comparison over the original ranks

§4. The point itself contributes to its finite rank.
Index the nonempty levels by their predecessors. Countable
subadditivity suffices on the original levels, while the measurable
comparison sets are disjoint because they have distinct ranks.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure E3

variable {S T V : Set E3} {e : E3} {P : E3 → Plane}

theorem tube_wall_rank_index {x : E3} (hx : x ∈ S) (hr : tubeRank S e P x < ⊤) :
    ∃ k : ℕ, tubeRank S e P x = (k : ENat) + 1 := by
  have hn : tubeRank S e P x ≠ 0 := encard_ne_zero_of_mem (a := x) ⟨hx,rfl,le_rfl⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (ENat.toNat_pos hn hr.ne).ne'
  exact ⟨k,by simpa only [Nat.cast_succ] using (ENat.toNat_eq_iff (Nat.succ_ne_zero k)).mp hk⟩

theorem tube_wall_rank_sum {f : E3 → ℝ≥0∞} {C : ℝ≥0∞} (hT : T ⊆ S)
    (hr : ∀ x ∈ T, tubeRank S e P x < ⊤)
    (h : ∀ k : ℕ, let A := {x ∈ T | tubeRank S e P x = (k : ENat) + 1}
      A.Nonempty → ∃ B : Set E3, MeasurableSet B ∧ B ⊆ V ∧
        (∀ x ∈ B, tubeRank S e P x = (k : ENat) + 1) ∧
        (∫⁻ x in A, f x ∂μ) ≤ C * ∫⁻ x in B, f x ∂μ) :
    (∫⁻ x in T, f x ∂μ) ≤ C * ∫⁻ x in V, f x ∂μ := by
  let A := fun k : ℕ => {x ∈ T | tubeRank S e P x = (k : ENat) + 1}
  let I := {k : ℕ // (A k).Nonempty}
  let B := fun i : I => (h i i.property).choose
  have hb (i : I) : MeasurableSet (B i) ∧ B i ⊆ V ∧
      (∀ x ∈ B i, tubeRank S e P x = (i.val : ENat) + 1) ∧
      (∫⁻ x in A i, f x ∂μ) ≤ C * ∫⁻ x in B i, f x ∂μ := (h i i.property).choose_spec
  have hcov : T ⊆ ⋃ i : I, A i := by
    intro x hx
    obtain ⟨k,hk⟩ := tube_wall_rank_index (hT hx) (hr x hx)
    exact mem_iUnion.mpr ⟨⟨k,x,hx,hk⟩,hx,hk⟩
  have hd : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
    have he : (↑(i.val.succ) : ENat) = ↑(j.val.succ) := by
      simpa only [Nat.cast_succ] using ((hb i).2.2.1 x hi).symm.trans ((hb j).2.2.1 x hj)
    exact Nat.succ.inj (by simpa only [ENat.toNat_natCast] using congrArg ENat.toNat he)
  calc
    _ ≤ ∫⁻ x in ⋃ i : I, A i, f x ∂μ := lintegral_mono_set hcov
    _ ≤ ∑' i : I, ∫⁻ x in A i, f x ∂μ := lintegral_iUnion_le _ _
    _ ≤ C * ∫⁻ x in ⋃ i : I, B i, f x ∂μ := by
      rw [lintegral_iUnion (fun i => (hb i).1) hd,← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun i => (hb i).2.2.2
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set (iUnion_subset fun i => (hb i).2.1)) C

end RemovableSingularityLean.OneSidedCurvature
