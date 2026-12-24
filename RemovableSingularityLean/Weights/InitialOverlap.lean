/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialWeight
import RemovableSingularityLean.RemovalCriteria.GrowthAnnulusSum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Overlap of enlarged dyadic annuli

§6. In each residue class modulo four the annuli are
pairwise disjoint since both radial inequalities are strict.
-/

public section

namespace RemovableSingularityLean.Weights

open RemovalCriteria MeasureTheory Set Real
open scoped ENNReal Function

/-- The enlarged annulus centered at the dyadic half-radius. -/
@[expose] noncomputable def initialWide (j : ℕ) : Set E3 :=
  {x | (growthRadius j / 2) / 4 < ‖x‖ ∧ ‖x‖ < 4 * (growthRadius j / 2)}

theorem initial_wide_measurable (j : ℕ) : MeasurableSet (initialWide j) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

private theorem initial_wide_disjoint {i j : ℕ} (h : i + 4 ≤ j) :
    Disjoint (initialWide i) (initialWide j) := by
  have he : growthRadius (i + 4) = growthRadius i / 16 := by
    unfold growthRadius
    rw [Nat.cast_add, show -((i + ↑(4 : ℕ) : ℝ) * log 2) =
      -(i * log 2) - ↑(4 : ℕ) * log 2 by ring, exp_sub, exp_nat_mul, exp_log zero_lt_two]
    norm_num
  have hr := growth_radius_anti h
  rw [he] at hr
  exact Set.disjoint_left.mpr fun _ hx hy => by linarith only [hx.1, hy.2, hr]

theorem initial_overlap (A : Set E3) (f : E3 → ℝ≥0∞) (ν : Measure E3) (hm : MeasurableSet A) :
    (∑' j : ℕ, ∫⁻ x in A ∩ initialWide j, f x ∂ν) ≤ 4 * (∫⁻ x in A, f x ∂ν) := by
  let J := fun j => ∫⁻ x in A ∩ initialWide j, f x ∂ν
  have h (r : Fin 4) : (∑' k : ℕ, J (k * 4 + r)) ≤ ∫⁻ x in A, f x ∂ν := by
    let B := fun k : ℕ => A ∩ initialWide (k * 4 + r)
    have hd : Pairwise (Disjoint on B) := by
      have aux (i j : ℕ) (hij : i < j) : Disjoint (B i) (B j) :=
        (initial_wide_disjoint (i := i * 4 + r) (j := j * 4 + r) (by omega)).mono
          inter_subset_right inter_subset_right
      intro i j hne
      exact hne.lt_or_gt.elim (aux i j) (fun h => (aux j i h).symm)
    change (∑' k : ℕ, ∫⁻ x in B k, f x ∂ν) ≤ _
    rw [← lintegral_iUnion (fun _ => hm.inter (initial_wide_measurable _)) hd]
    exact lintegral_mono_set (iUnion_subset fun _ => inter_subset_left)
  rw [← (Nat.divModEquiv 4).symm.tsum_eq J, tsum_prod', tsum_comm, tsum_fintype]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun r _ => h r)).trans_eq ?_
  simp [nsmul_eq_mul]

end RemovableSingularityLean.Weights
