/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthAnnulusArea
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# Summing the annular area bounds

§3. The half-open annuli are disjoint, and the cutoff
equals one on every annulus in the sum.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric MeasureTheory Set Real

theorem growth_radius_anti : Antitone growthRadius := by
  intro i k hik
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hik) (log_pos one_lt_two).le))

theorem growth_annulus_sum {S W : Set E3} {j₀ j : ℕ} {s : ℝ} {ζ : E3 → ℝ}
    (hm : MeasurableSet S) (hμ : surfaceMeasure E3 (S ∩ W) < ⊤)
    (hw : closedBall (0 : E3) (growthRadius j₀) \ {0} ⊆ W) (hs : s ≤ 2)
    (hζ : ∀ x, growthRadius j ≤ ‖x‖ → ‖x‖ ≤ growthRadius j₀ → ζ x = 1)
    (hi : IntegrableOn (fun x => ‖x‖ ^ (s - 2) * ζ x ^ 2) (S ∩ W) (surfaceMeasure E3)) :
    (∑ i ∈ Finset.Ico j₀ j, dyadicWeight (growthArea S) s i) ≤
      ∫ x in S ∩ W, ‖x‖ ^ (s - 2) * ζ x ^ 2 ∂surfaceMeasure E3 := by
  let I := Finset.Ico j₀ j
  let A := fun i => S ∩ growthAnnulus i
  let F := fun x => ‖x‖ ^ (s - 2) * ζ x ^ 2
  have hsep {i k : ℕ} (h : i < k) : growthRadius k ≤ growthRadius i / 2 := by
    refine (growth_radius_anti (Nat.succ_le_of_lt h)).trans_eq ?_
    unfold growthRadius
    rw [Nat.cast_succ, show -((i + 1 : ℝ) * log 2) = -(i * log 2) - log 2 by ring,
      exp_sub, exp_log zero_lt_two]
  have hd : (I : Set ℕ).PairwiseDisjoint A := by
    have aux (i k : ℕ) (h : i < k) : Disjoint (A i) (A k) := by
      exact Set.disjoint_left.mpr fun _ hx hy => hx.2.1.not_ge (hy.2.2.trans (hsep h))
    intro i _ k _ hne
    exact hne.lt_or_gt.elim (aux i k) (fun h => (aux k i h).symm)
  have hA (i : ℕ) : MeasurableSet (A i) := hm.inter
    ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const))
  have hsub : ∀ i ∈ I, A i ⊆ S ∩ W := by
    intro i hi' x hx
    refine ⟨hx.1, hw ⟨mem_closedBall_zero_iff.mpr
      (hx.2.2.trans (growth_radius_anti (Finset.mem_Ico.mp hi').1)), ?_⟩⟩
    exact norm_pos_iff.mp ((half_pos (exp_pos _)).trans hx.2.1)
  calc
    _ ≤ ∑ i ∈ I, ∫ x in A i, F x ∂surfaceMeasure E3 := by
      refine Finset.sum_le_sum fun i hi' => ?_
      refine (growth_annulus_area hs S i ((measure_mono (hsub i hi')).trans_lt hμ)).2.trans_eq ?_
      refine setIntegral_congr_fun (hA i) fun x hx => ?_
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hi'
      have hz := hζ x ((hsep h₂).trans hx.2.1.le) (hx.2.2.trans (growth_radius_anti h₁))
      simp only [F, hz, one_pow, mul_one]
    _ = ∫ x in ⋃ i ∈ I, A i, F x ∂surfaceMeasure E3 :=
      (integral_biUnion_finset I (fun i _ => hA i) hd (fun i h => hi.mono_set (hsub i h))).symm
    _ ≤ _ := setIntegral_mono_set hi
      (ae_of_all _ fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (sq_nonneg _))
      (ae_of_all _ (iUnion₂_subset hsub))

end RemovableSingularityLean.RemovalCriteria
