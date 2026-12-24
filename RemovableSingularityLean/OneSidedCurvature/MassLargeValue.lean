/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassPotential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large values on the comparison interval

§4. Use the curvature potential on the comparison interval
and enlarge the integral to the entire ray by nonnegativity.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory Filter

/-- If every value in the comparison interval has at least half the size of the
value at the ray point, the curvature term controls that value. -/
theorem mass_large_value (s : ℝ) (hs : 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j κ w : ℝ → ℝ) (a b r L R T : ℝ),
      0 ≤ a → a < b → b ≤ R → 0 < T → 0 < L →
      ContinuousOn j (Icc 0 R) → ContinuousOn κ (Icc 0 R) → ContinuousOn w (Icc 0 R) →
      (∀ u ∈ Icc 0 R, 0 ≤ j u ∧ 0 ≤ κ u) →
      (∀ u ∈ Icc a b, |w r| / 2 ≤ |w u|) →
      (∫ u in Ioc a b, j u) ≤ L * (4 * T) ^ 2 →
      L / 2 ≤ (∫ u in Ioc a b, (κ u) ^ 2 * j u) →
      L * |w r| ^ s ≤ C * T ^ (s - 2) * ∫ u in Ioc 0 R, κ u ^ s * |w u| ^ s * j u := by
  obtain ⟨C, hC, hpot⟩ := mass_potential s hs
  refine ⟨2 ^ s * C * 4 ^ (s - 2), by positivity, ?_⟩
  intro j κ w a b r L R T ha hab hb hT hL hj hκ hw hpos hlarge hmass hcurv
  have hsub := Icc_subset_Icc ha hb
  have hsub' := Ioc_subset_Ioc ha hb
  have hs₀ : 0 ≤ s := zero_le_two.trans hs.le
  have h := hpot j κ w a b (4 * T) L (|w r| / 2) hab (by positivity) hL (by positivity)
    (hj.mono hsub) (hκ.mono hsub) (hw.mono hsub)
    (fun u hu => ⟨(hpos _ (hsub hu)).1, (hpos _ (hsub hu)).2, hlarge _ hu⟩) hmass hcurv
  have hf : IntegrableOn (fun u => κ u ^ s * |w u| ^ s * j u) (Ioc 0 R) :=
    (((hκ.rpow_const (fun _ _ => Or.inr hs₀)).mul
      (hw.abs.rpow_const (fun _ _ => Or.inr hs₀))).mul hj).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have hf₀ : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun u => κ u ^ s * |w u| ^ s * j u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨hj₀, hκ₀⟩ := hpos u (Ioc_subset_Icc_self hu)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ₀ _) (Real.rpow_nonneg (abs_nonneg _) _)) hj₀
  have hi := setIntegral_mono_set hf hf₀ (Eventually.of_forall fun _ => @hsub' _)
  have he := h.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [Real.div_rpow (abs_nonneg _) zero_le_two, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos two_pos s), Real.mul_rpow (by positivity) hT.le] at he
  exact he.trans_eq (by ring)

end RemovableSingularityLean.OneSidedCurvature
