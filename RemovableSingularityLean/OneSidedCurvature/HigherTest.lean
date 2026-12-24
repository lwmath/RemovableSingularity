/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassGradient
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the two tests for higher integrability

§4. Bound the full gradient in the stability test
before absorbing the logarithmic energy. The continuous upper weight
makes it possible to split the integrals on each surface patch.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set LocalGeometry RemovalCriteria
open scoped ContDiff

variable {η D : ℝ} {S M : Set E3} {ζ : E3 → ℝ}

private theorem higher_stability_gradient {z : ℝ} (hη : 0 < η) (hz : 0 ≤ z)
    (L G : E3) :
    ‖(η / 2 * z) • L + G‖ ^ 2 + z ^ 2 ≤
      η ^ 2 * z ^ 2 * ‖L‖ ^ 2 + 2 * (‖G‖ ^ 2 + z ^ 2) := by
  have ht := norm_add_le ((η / 2 * z) • L) G
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at ht
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  linarith only [hsq, sq_nonneg (η / 2 * z * ‖L‖ - ‖G‖), sq_nonneg (η * z * ‖L‖),
    sq_nonneg z]

/-- At one point, compare the leading term to the tested potential,
then bound the two right-hand sides by a common weighted energy. -/
theorem higher_test_bounds {k z v : ℝ} {G L : E3} (hD : 0 < D) (hη : 0 < η)
    (hz : 0 ≤ z) (hv : 0 ≤ v) (hc : v ≤ D * (1 + k)) :
    let Y := (D * (1 + k)) ^ η * (‖G‖ ^ 2 + z ^ 2)
    v ^ (2 + η) * z ^ 2 ≤ 2 * D ^ 2 * (k ^ 2 * (v ^ (η / 2) * z) ^ 2) + 2 * D ^ 2 * Y ∧
    v ^ η * ‖G‖ ^ 2 ≤ Y ∧
    v ^ η * (‖(η / 2 * z) • L + G‖ ^ 2 + z ^ 2) ≤
      η ^ 2 * (v ^ η * z ^ 2 * ‖L‖ ^ 2) + 2 * Y := by
  intro Y
  have hY : v ^ η * (‖G‖ ^ 2 + z ^ 2) ≤ Y :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv hc hη.le) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have hhalf : (v ^ (η / 2)) ^ 2 = v ^ η := by
      rw [← Real.rpow_mul_natCast hv, show η / 2 * ↑(2 : ℕ) = η by push_cast; ring]
    have hsq : v ^ 2 ≤ 2 * D ^ 2 * (k ^ 2 + 1) := by
      refine (pow_le_pow_left₀ hv hc 2).trans ?_
      rw [mul_pow, mul_assoc]
      have ht := mul_le_mul_of_nonneg_left (sq_nonneg (k - 1)) (sq_nonneg D)
      linarith only [ht]
    have hz' : v ^ η * z ^ 2 ≤ Y :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg ‖G‖))
        (Real.rpow_nonneg hv _)).trans hY
    rw [Real.rpow_add_of_nonneg hv (by norm_num) hη.le, Real.rpow_two, mul_assoc,
      mul_pow, hhalf]
    refine (mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ v ^ η * z ^ 2)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ 2 * D ^ 2)]
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg z))
      (Real.rpow_nonneg hv _)).trans hY
  · have h := mul_le_mul_of_nonneg_left (higher_stability_gradient hη hz L G)
      (Real.rpow_nonneg hv η)
    linarith only [h, hY]

theorem higher_weight_continuous (hη : 0 < η) (hs : embedded_surface S)
    (hm : M ⊆ S) (hz : ContDiff ℝ 1 ζ) :
    ContinuousOn (fun x => (D * (1 + gapBaseCurvature S x)) ^ η *
      (‖gapBaseGradient S ζ x‖ ^ 2 + ζ x ^ 2)) M := by
  have hg := mass_gradient_continuous (w := ζ) hs hm
    (fun _ _ => hz.contDiffAt.contDiffWithinAt)
  have hc := (continuousOn_gapBaseCurvature hs).mono hm
  exact ((continuousOn_const.mul (continuousOn_const.add hc)).rpow_const
    (fun _ _ => Or.inr hη.le)).mul ((hg.pow 2).add (hz.continuous.continuousOn.pow 2))

/-- A bound depending on this test alone, used only to justify
cancellation. No total area hypothesis is needed. -/
theorem higher_support_bound {q : ℝ} {U : Set E3} {u : E3 → ℝ}
    (hq : 0 < q) (hs : embedded_surface S) (hp : proper_in S U)
    (hk : HasCompactSupport u) (hU : tsupport u ⊆ U) (hn : ∀ x, 0 ≤ u x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S ∩ U,
      (1 + gapBaseCurvature S x) ^ q * u x ^ q ≤
        B * (‖gapBaseGradient S u x‖ ^ q + u x ^ q) := by
  obtain ⟨C, hC⟩ := (hp.isCompact_inter hk hU).exists_bound_of_continuousOn
    ((continuousOn_gapBaseCurvature hs).mono inter_subset_left)
  refine ⟨(1 + |C|) ^ q, by positivity, ?_⟩
  intro x hx
  have hh := hn x
  by_cases hu : x ∈ tsupport u
  · have hm : gapBaseCurvature S x ≤ |C| := (le_abs_self _).trans
      ((hC x ⟨hx.1, hu⟩).trans (le_abs_self C))
    have hc := gapBaseCurvature_nonneg S x
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (add_le_add_right hm 1) hq.le)
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity) (by positivity)
  · rw [image_eq_zero_of_notMem_tsupport hu, Real.zero_rpow hq.ne', mul_zero]
    positivity

end RemovableSingularityLean.OneSidedCurvature
