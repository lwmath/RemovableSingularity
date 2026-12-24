/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The curvature potential on a high-curvature interval

§4. Compare the square and the s-th power of the dimensionless
curvature 2Tκ. The Jacobian mass pays for the part where 2Tκ is small.
The resulting estimate allows the Jacobian to vanish at the left endpoint.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory

private theorem mass_square_weight {s x A w : ℝ} (hs : 2 < s) (hx : 0 ≤ x)
    (hA : 0 ≤ A) (hw : A ≤ |w|) :
    x ^ 2 * A ^ s ≤ A ^ s + x ^ s * |w| ^ s := by
  have ha := Real.rpow_nonneg hA s
  have hxs := Real.rpow_nonneg hx s
  rcases le_total x 1 with h | h
  · exact (mul_le_of_le_one_left ha (pow_le_one₀ hx h)).trans
      (le_add_of_nonneg_right (mul_nonneg hxs (Real.rpow_nonneg (abs_nonneg _) _)))
  · have hpow : x ^ 2 ≤ x ^ s := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le h hs.le
    exact (mul_le_mul hpow (Real.rpow_le_rpow hA hw (zero_le_two.trans hs.le)) ha hxs).trans
      (le_add_of_nonneg_left ha)

/-- If the weight stays above A and the second curvature moment is large on a ray interval,
then its weighted s-th curvature moment controls L times the s-th power of A. -/
theorem mass_potential (s : ℝ) (hs : 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j κ w : ℝ → ℝ) (a b T L A : ℝ),
      a < b → 0 < T → 0 < L → 0 ≤ A →
      ContinuousOn j (Icc a b) → ContinuousOn κ (Icc a b) → ContinuousOn w (Icc a b) →
      (∀ u ∈ Icc a b, 0 ≤ j u ∧ 0 ≤ κ u ∧ A ≤ |w u|) →
      (∫ u in Ioc a b, j u) ≤ L * T ^ 2 →
      L / 2 ≤ (∫ u in Ioc a b, (κ u) ^ 2 * j u) →
      L * A ^ s ≤ C * T ^ (s - 2) * ∫ u in Ioc a b, κ u ^ s * |w u| ^ s * j u := by
  refine ⟨2 ^ s, Real.rpow_pos_of_pos two_pos s, ?_⟩
  intro j κ w a b T L A _ hT _ hA hj hκ hw hpos hmass hcurv
  have hs₀ : 0 ≤ s := zero_le_two.trans hs.le
  have ht := mul_nonneg zero_le_two hT.le
  have ha := Real.rpow_nonneg hA s
  have hj' : IntegrableOn j (Ioc a b) :=
    hj.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : IntegrableOn (fun u => κ u ^ 2 * j u) (Ioc a b) :=
    ((hκ.pow 2).mul hj).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hw' : IntegrableOn (fun u => κ u ^ s * |w u| ^ s * j u) (Ioc a b) :=
    (((hκ.rpow_const (fun _ _ => Or.inr hs₀)).mul
      (hw.abs.rpow_const (fun _ _ => Or.inr hs₀))).mul hj).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have h : (2 * T) ^ 2 * A ^ s * (∫ u in Ioc a b, κ u ^ 2 * j u) ≤
      A ^ s * (∫ u in Ioc a b, j u) +
        (2 * T) ^ s * (∫ u in Ioc a b, κ u ^ s * |w u| ^ s * j u) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hj'.const_mul _) (hw'.const_mul _)]
    refine setIntegral_mono_on (hi.const_mul _) ((hj'.const_mul _).add (hw'.const_mul _))
      measurableSet_Ioc ?_
    intro u hu
    obtain ⟨hj₀, hκ₀, hw₀⟩ := hpos u (Ioc_subset_Icc_self hu)
    have hpt := mul_le_mul_of_nonneg_right
      (mass_square_weight hs (mul_nonneg ht hκ₀) hA hw₀) hj₀
    rw [mul_pow, Real.mul_rpow ht hκ₀] at hpt
    convert hpt using 1 <;> ring
  have hpow : T ^ s = T ^ (s - 2) * T ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hT, sub_add_cancel]
  have hlow := (mul_le_mul_of_nonneg_left hcurv (mul_nonneg (sq_nonneg _) ha)).trans h
  rw [Real.mul_rpow zero_le_two hT.le, hpow] at hlow
  apply (mul_le_mul_iff_right₀ (pow_pos hT 2)).mp
  linarith only [hlow, mul_le_mul_of_nonneg_left hmass ha]

end RemovableSingularityLean.OneSidedCurvature
