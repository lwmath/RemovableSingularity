/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAveragedCoefficients
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stability of the interior average

§6. The interior coefficient is at most one for almost
every bias. Subtract the fields inside both integrals to carry the
same uniform error through the average.
-/

public section

namespace RemovableSingularityLean.Weights

open Set MeasureTheory OrderedLine Finset

variable {s : Finset ℝ} {i : ℝ} {k a m : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hk : Continuous k) (hint : Integrable k) (hs : Function.support k ⊆ Iic B)
  (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T) (hn : ∀ v, 0 ≤ k v)
  (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s) (ha : Set.InjOn a s) (h0 : a i = 0)

include hk hint hs hone hθ ht hn hm hi ha h0

theorem band_mean_norm [CompleteSpace E] {V : ℝ → E} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ y ∈ s, ‖V y‖ ≤ C) :
    ‖∫ u, bandH k θ s a m T V u ∂biasMeasure‖ ≤ C := by
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq ?_
  · filter_upwards [band_coefficients hk hint hs hone hθ ht hn hm hi ha h0] with u hu
    have hr : entryTime 0 (a i) u = 0 := by rw [h0,entryTime_self]
    exact (band_interior_bound hk hint hs hone hθ ht hm hi
      (r := fun y => entryTime 0 (a y) u) hr hn hv).2.trans
      (mul_le_of_le_one_left hC ((le_add_of_nonneg_right hu.2.1).trans hu.2.2.2))
  rw [probReal_univ,mul_one]

theorem band_mean_error [CompleteSpace E] {V W : ℝ → E} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ y ∈ s, ‖V y - W y‖ ≤ C) :
    ‖(∫ u, bandH k θ s a m T V u ∂biasMeasure) -
      (∫ u, bandH k θ s a m T W u ∂biasMeasure)‖ ≤ C := by
  have hI := band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 (E := E)
  have he (u : Bias) : bandH k θ s a m T V u - bandH k θ s a m T W u =
      bandH k θ s a m T (fun y => V y - W y) u := by
    let r := fun y => entryTime 0 (a y) u
    have hr : r i = 0 := by simp only [r,h0,entryTime_self]
    have hV := band_section_mean hk hint hs hone hθ ht hm hi hr V
    have hW := band_section_mean hk hint hs hone hθ ht hm hi hr W
    unfold bandH bandInterior
    unfold bandDensity at hV hW
    rw [← integral_sub hV hW]
    simp only [bandMean,smul_sub,sum_sub_distrib,r]
  rw [← integral_sub (hI V).1 (hI W).1,integral_congr_ae (Filter.Eventually.of_forall he)]
  exact band_mean_norm hk hint hs hone hθ ht hn hm hi ha h0 (V := fun y => V y - W y) hC hv

end RemovableSingularityLean.Weights
