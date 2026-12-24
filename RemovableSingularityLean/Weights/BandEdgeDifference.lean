/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.OrderedLine.Crossing
import RemovableSingularityLean.OrderedLine.WeightCommutator
import RemovableSingularityLean.OrderedLine.ApplyLine

/-!
# Comparing the edge averages of two fields

§6. Subtract the fields inside the average,
including the partially admitted mean. Only the difference of the
fields needs a bound on the atoms.
-/

public section

namespace RemovableSingularityLean.Weights

open Set OrderedLine MeasureTheory

theorem band_edge_difference {s : Finset ℝ} {m k : ℝ → ℝ} {θ T L J A B : ℝ}
    {Y V Z : ℝ → E3} (hm : ∀ z ∈ s, 0 < m z) (hx : (0 : ℝ) ∈ s)
    (hθ : 0 < θ) (ht : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Icc (L-J) (L+J)) (hn : ∀ v, 0 ≤ k v)
    (hone : ∫ v, k v = 1) (hA : 0 < A) (hB : 0 < B)
    (hy : ∀ y ∈ s, y ≠ 0 → ‖Y y‖ ≤ A)
    (hz : ∀ z ∈ s, ‖V z - Z z‖ ≤ B) :
    |edgeAverage s m k θ T (fun _ _ y => Y y) V 0 -
      edgeAverage s m k θ T (fun _ _ y => Y y) Z 0| ≤ 2 * A * B := by
  let U := fun (_ : Bias) (_ y : ℝ) => A⁻¹ • Y y
  let D := fun z => B⁻¹ • (V z - Z z)
  have hu : ∀ y ∈ s, y ≠ 0 → ∀ u, ‖U u 0 y‖ ≤ 1 := by
    intro y hys hne u
    unfold U
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), inv_mul_le_iff₀ hA, mul_one]
    exact hy y hys hne
  have hd : ∀ z ∈ s, ‖D z‖ ≤ 1 := by
    intro z hzs
    unfold D
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le), inv_mul_le_iff₀ hB, mul_one]
    exact hz z hzs
  have hmeas : ∀ y ∈ s, y ≠ 0 → StronglyMeasurable (fun u => U u 0 y) :=
    fun _ _ _ => stronglyMeasurable_const
  have hsub := edgeAverage_sub_local (Y := U) hm hθ hk hs hn hθ le_rfl hx hmeas hu T
    (fun z => B⁻¹ • V z) (fun z => B⁻¹ • Z z) D 1
    (fun _ _ _ => by simp only [one_smul, D, smul_sub])
  rw [one_mul] at hsub
  have he (R : ℝ → E3) :
      edgeAverage s m k θ T (fun _ _ y => Y y) R 0 =
        A * B * edgeAverage s m k θ T U (fun z => B⁻¹ • R z) 0 := by
    simpa only [U, smul_inv_smul₀ hA.ne', smul_inv_smul₀ hB.ne'] using
      edgeAverage_smul (s := s) (m := m) (k := k) (θ := θ) (T := T)
        U (fun z => B⁻¹ • R z) A B 0
  rw [he V, he Z, ← mul_sub, ← hsub, abs_mul, abs_of_pos (mul_pos hA hB),
    ← Real.norm_eq_abs, mul_assoc (2 : ℝ), mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (norm_edgeAverage_le_two (Y := U) hm hx hθ (WithTop.coe_pos.mpr ht) hk hs hn hone hd hmeas hu)
    (mul_pos hA hB).le

end RemovableSingularityLean.Weights
