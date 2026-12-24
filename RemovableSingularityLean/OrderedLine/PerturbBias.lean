/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.Crossing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translating the bias in a one-sided entry sum

After a signed shift of the bias the change is charged to a difference
of two profile sums. Integration cancels the shifted sum, apart from
the small boundary intervals. Reversing the two configurations cancels
the remaining signed difference.
-/

public section

open MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {C δ ε : ℝ} {F H : Bias → G} {P Q : Bias → ℝ}

private noncomputable def biasExtension {E : Type*} [Zero E] (f : Bias → E) (t : ℝ) : E :=
  if h : t ∈ Bias then f ⟨t, h⟩ else 0

private theorem biasExtension_eq {E : Type*} [Zero E] (f : Bias → E) (t : Bias) :
    biasExtension f t = f t := by rw [biasExtension, dite_eq_left t.property]

private theorem biasExtension_indicator {E : Type*} [Zero E] (f : Bias → E) :
    Bias.indicator (biasExtension f) = biasExtension f := by
  funext t
  by_cases h : t ∈ Bias
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, biasExtension, dite_eq_right h]

omit [NormedSpace ℝ G] in
private theorem integrable_biasExtension (hf : Integrable F biasMeasure) :
    Integrable (biasExtension F) := by
  rw [← biasExtension_indicator, integrable_indicator_iff (show MeasurableSet Bias from
    measurableSet_Icc), integrableOn_iff_comap_subtypeVal measurableSet_Icc]
  rw [biasMeasure, integrable_smul_measure (by norm_num) ENNReal.ofReal_ne_top] at hf
  simpa only [Function.comp_def, biasExtension_eq] using hf

private theorem integral_biasExtension (f : Bias → G) :
    (∫ t, f t ∂biasMeasure) = (2 : ℝ) • ∫ t, biasExtension f t := by
  rw [biasMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
    ← biasExtension_indicator, integral_indicator (show MeasurableSet Bias from measurableSet_Icc),
    ← integral_subtype_comap measurableSet_Icc]
  simp only [biasExtension_eq]

private noncomputable def boundaryCost (C a b t : ℝ) : ℝ :=
  (Set.Icc a b).indicator (fun _ => 48 * C) t

private theorem boundaryCost_nonneg (hC : 0 ≤ C) (a b t : ℝ) :
    0 ≤ boundaryCost C a b t :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

private theorem integrable_boundaryCost (C a b : ℝ) : Integrable (boundaryCost C a b) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((continuous_const (y := 48 * C)).continuousOn.integrableOn_Icc)

private theorem integral_boundaryCost {a b : ℝ} (C : ℝ) (hab : a ≤ b) :
    (∫ t, boundaryCost C a b t) = (b - a) * (48 * C) := by
  unfold boundaryCost
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

variable (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hε : |ε| ≤ δ)
  (hF : Integrable F biasMeasure) (hH : Integrable H biasMeasure)
  (hP : Integrable P biasMeasure) (hQ : Integrable Q biasMeasure)
  (hbP : ∀ u, 0 ≤ P u ∧ P u ≤ 4) (hbQ : ∀ u, 0 ≤ Q u ∧ Q u ≤ 4)
  (hbF : ∀ u, ‖F u‖ ≤ 2 * C * P u) (hbH : ∀ u, ‖H u‖ ≤ 2 * C * Q u)

include hC hδ hε hbP hbQ hbF hbH in
omit [NormedSpace ℝ G] in
private theorem bias_shift_pointwise
    (hs : ∀ u v : Bias, (v : ℝ) = (u : ℝ) + ε →
      ‖F u - H v‖ ≤ 10 * C * ((1 + 16 * δ) * P u - Q v)) (t : ℝ) :
    ‖biasExtension F t - biasExtension H (t + ε)‖ ≤
      10 * C * ((1 + 16 * δ) * biasExtension P t - biasExtension Q (t + ε)) +
      boundaryCost C (1 / 4 - δ) (1 / 4) t + boundaryCost C (3 / 4) (3 / 4 + δ) t := by
  have h₁ := boundaryCost_nonneg hC (1 / 4 - δ) (1 / 4) t
  have h₂ := boundaryCost_nonneg hC (3 / 4) (3 / 4 + δ) t
  unfold biasExtension
  by_cases ht : t ∈ Bias
  · rw [dite_eq_left ht, dite_eq_left ht]
    by_cases hv : t + ε ∈ Bias
    · rw [dite_eq_left hv, dite_eq_left hv]
      exact ((hs ⟨t, ht⟩ ⟨t + ε, hv⟩ rfl).trans
        (le_add_of_nonneg_right h₁)).trans (le_add_of_nonneg_right h₂)
    · rw [dite_eq_right hv, dite_eq_right hv, sub_zero, sub_zero]
      have hp := mul_nonneg hC (hbP ⟨t, ht⟩).1
      linarith only [hbF ⟨t, ht⟩, hp, mul_nonneg hδ hp, h₁, h₂]
  rw [dite_eq_right ht, dite_eq_right ht, mul_zero, zero_sub, norm_neg]
  by_cases hv : t + ε ∈ Bias
  · rw [dite_eq_left hv, dite_eq_left hv]
    have h₃ := mul_le_mul_of_nonneg_left (hbQ ⟨t + ε, hv⟩).2 hC
    rcases lt_or_ge t (1 / 4) with h | h
    · have h₄ : t ∈ Set.Icc (1 / 4 - δ) (1 / 4) :=
        ⟨by linarith only [hv.1, (abs_le.mp hε).2], h.le⟩
      rw [boundaryCost, Set.indicator_of_mem h₄]
      linarith only [h₃, hbH ⟨t + ε, hv⟩, h₂]
    · have h₄ : t ∈ Set.Icc (3 / 4) (3 / 4 + δ) :=
        ⟨le_of_not_gt fun h' => ht ⟨h, h'.le⟩, by linarith only [hv.2, (abs_le.mp hε).1]⟩
      rw [show boundaryCost C (3 / 4) (3 / 4 + δ) t = 48 * C from Set.indicator_of_mem h₄ _]
      linarith only [h₃, hbH ⟨t + ε, hv⟩, h₁]
  · rw [dite_eq_right hv, dite_eq_right hv, norm_zero, sub_zero,
      mul_zero, zero_add]
    exact add_nonneg h₁ h₂

include hC hδ hε hF hH hP hQ hbP hbQ hbF hbH in
private theorem integral_bias_shift_one
    (hs : ∀ u v : Bias, (v : ℝ) = (u : ℝ) + ε →
      ‖F u - H v‖ ≤ 10 * C * ((1 + 16 * δ) * P u - Q v)) :
    ‖(∫ u, F u ∂biasMeasure) - ∫ u, H u ∂biasMeasure‖ ≤
      10 * C * ((1 + 16 * δ) * (∫ u, P u ∂biasMeasure) - ∫ u, Q u ∂biasMeasure) +
      192 * C * δ := by
  have hf := integrable_biasExtension hF
  have hh := (integrable_biasExtension hH).comp_add_right ε
  have hp := (integrable_biasExtension hP).const_mul (1 + 16 * δ)
  have hq := (integrable_biasExtension hQ).comp_add_right ε
  have h₀ := (hp.sub hq).const_mul (10 * C)
  have h₁ := integrable_boundaryCost C (1 / 4 - δ) (1 / 4)
  have h₂ := integrable_boundaryCost C (3 / 4) (3 / 4 + δ)
  have h := integral_mono (hf.sub hh).norm ((h₀.add h₁).add h₂)
    (bias_shift_pointwise hC hδ hε hbP hbQ hbF hbH hs)
  rw [integral_add' (h₀.add h₁) h₂, integral_add' h₀ h₁, integral_const_mul,
    integral_sub' hp hq, integral_const_mul, integral_add_right_eq_self,
    integral_boundaryCost C (sub_le_self _ hδ),
    integral_boundaryCost C (le_add_of_nonneg_right hδ)] at h
  have he : ‖(∫ t, biasExtension F t) - ∫ t, biasExtension H t‖ ≤
      ∫ t, ‖(biasExtension F - fun z => biasExtension H (z + ε)) t‖ := by
    rw [← integral_add_right_eq_self (biasExtension H) ε, ← integral_sub hf hh]
    exact norm_integral_le_integral_norm _
  rw [integral_biasExtension, integral_biasExtension, integral_biasExtension,
    integral_biasExtension, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    smul_eq_mul, smul_eq_mul]
  linarith only [he.trans h]

include hC hδ hε hF hH hP hQ hbP hbQ hbF hbH in
/-- Uniform bound for one side of the entry sum. The two shifted
estimates are required only for changes at most `1 / 5`. -/
theorem integral_bias_shift_pair
    (hs : δ ≤ 1 / 5 → ∀ u v : Bias, (v : ℝ) = (u : ℝ) + ε →
      ‖F u - H v‖ ≤ 10 * C * ((1 + 16 * δ) * P u - Q v))
    (hs' : δ ≤ 1 / 5 → ∀ u v : Bias, (v : ℝ) = (u : ℝ) + ε →
      ‖H u - F v‖ ≤ 10 * C * ((1 + 16 * δ) * Q u - P v)) :
    ‖(∫ u, F u ∂biasMeasure) - ∫ u, H u ∂biasMeasure‖ ≤ 832 * C * δ := by
  have h₁ : (∫ u, P u ∂biasMeasure) ≤ 4 :=
    (integral_mono hP (integrable_const _) (fun u => (hbP u).2)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have h₂ : (∫ u, Q u ∂biasMeasure) ≤ 4 :=
    (integral_mono hQ (integrable_const _) (fun u => (hbQ u).2)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  by_cases hd : δ ≤ 1 / 5
  · have h := integral_bias_shift_one hC hδ hε hF hH hP hQ hbP hbQ hbF hbH (hs hd)
    have h' := integral_bias_shift_one hC hδ hε hH hF hQ hP hbQ hbP hbH hbF (hs' hd)
    rw [norm_sub_rev] at h'
    linarith only [h, h', mul_le_mul_of_nonneg_left h₁ (mul_nonneg hC hδ),
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC hδ)]
  have he : ‖∫ u, F u ∂biasMeasure‖ ≤ 2 * C * (∫ u, P u ∂biasMeasure) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hP.const_mul _) (Eventually.of_forall hbF)
  have he' : ‖∫ u, H u ∂biasMeasure‖ ≤ 2 * C * (∫ u, Q u ∂biasMeasure) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hQ.const_mul _) (Eventually.of_forall hbH)
  refine (norm_sub_le _ _).trans ?_
  linarith only [he, he', hC, mul_le_mul_of_nonneg_left (le_of_not_ge hd) hC,
    mul_le_mul_of_nonneg_left h₁ hC, mul_le_mul_of_nonneg_left h₂ hC]

end RemovableSingularityLean.OrderedLine
