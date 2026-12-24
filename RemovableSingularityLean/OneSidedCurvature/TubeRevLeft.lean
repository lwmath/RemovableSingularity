/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRevSplit
public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic.Positivity

/-!
# Integrating the fourth-power split over the selected sets

§4. The restricted height and tilt are continuous. Use their
measurable restrictions to insert the band indicators and sum the
finitely many resulting lower integrals without a finiteness assumption.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

private theorem tube_rev_measurable {S : Set E3} {H f : E3 → ℝ}
    (hm : MeasurableSet S) (hch : ContinuousOn H S) (hcf : ContinuousOn f S) (a δ : ℝ) :
    MeasurableSet {y ∈ S | H y < a ∧ δ ≤ f y} := by
  have he : {y ∈ S | H y < a ∧ δ ≤ f y} =
      (Subtype.val : S → E3) '' {y : S | H y < a ∧ δ ≤ f y} := by
    ext y
    exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
  rw [he]
  have hH := (continuousOn_iff_continuous_domRestrict.mp hch).measurable
  have hf := (continuousOn_iff_continuous_domRestrict.mp hcf).measurable
  exact hm.subtype_image ((measurableSet_lt hH (measurable_const (a := a))).inter
    (measurableSet_le (measurable_const (a := δ)) hf))

theorem tube_rev_left {S : Set E3} {H f : E3 → ℝ} {p η δ c ℓ : ℝ} {N : ℕ}
    (hm : MeasurableSet S) (hp : 0 < p) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hd : δ ∈ Ioc (0 : ℝ) 1) (hc : c ∈ Ioc (0 : ℝ) 1) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1)
    (hH : ∀ x ∈ S, 0 < H x) (hf : ∀ x ∈ S, f x ∈ Icc (0 : ℝ) 1)
    (hN : ∀ x ∈ S, c * ℓ / 2 ^ N ≤ H x) (hch : ContinuousOn H S) (hcf : ContinuousOn f S) :
    let t := fun j : ℕ => c * ℓ / 2 ^ j
    (∫⁻ y in S, E (H y ^ (-(p + η) - 2) * f y ^ 4) ∂μ) ≤
      E δ * (∫⁻ y in S, E (H y ^ (-p) * (f y / H y) ^ (2 + η)) ∂μ) +
      E (1 / c ^ 3 / ℓ ^ 3) * (∫⁻ y in S, E (H y ^ (-p)) ∂μ) +
      E ((2 : ℝ) ^ (p + 3)) * ∑ j ∈ Finset.range N, E (t j ^ (-(p + η))) *
        ∫⁻ y in {y ∈ S | H y < 2 * t j ∧ δ ≤ f y}, E (f y ^ 2 / t j ^ 2) ∂μ := by
  intro t
  let T := fun j => {y ∈ S | H y < 2 * t j ∧ δ ≤ f y}
  let Q := fun j y => E (t j ^ (-(p + η))) * (T j).indicator (fun z => E (f z ^ 2 / t j ^ 2)) y
  have hT (j) : MeasurableSet (T j) := tube_rev_measurable hm hch hcf _ _
  have hQ (j) : AEMeasurable (Q j) ((μ).restrict S) :=
    aemeasurable_const.mul
      ((((hcf.pow 2).div_const (t j ^ 2)).aemeasurable hm).ennreal_ofReal.indicator (hT j))
  have hi : (∑ j ∈ Finset.range N, E (t j ^ (-(p + η))) *
      ∫⁻ y in T j, E (f y ^ 2 / t j ^ 2) ∂μ) =
      ∫⁻ y in S, ∑ j ∈ Finset.range N, Q j y ∂μ := by
    rw [lintegral_finsetSum' _ (fun j _ => hQ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Q]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator (hT j),
      Measure.restrict_restrict (hT j),inter_eq_self_of_subset_left
        (show T j ⊆ S from fun _ hy => hy.1)]
  have hn := fun x hx => (hH x hx).ne'
  have hη' := hη.1
  have hpow := hch.rpow_const (p := -p) (fun x hx => Or.inl (hn x hx))
  have hX : AEMeasurable (fun y => E δ * E (H y ^ (-p) * (f y / H y) ^ (2 + η)))
      ((μ).restrict S) := aemeasurable_const.mul
    ((hpow.mul ((hcf.div hch hn).rpow_const (fun _ _ => Or.inr (by positivity)))).aemeasurable hm
      |>.ennreal_ofReal)
  have hY : AEMeasurable (fun y => E (1 / c ^ 3 / ℓ ^ 3) * E (H y ^ (-p))) ((μ).restrict S) :=
    aemeasurable_const.mul (hpow.aemeasurable hm).ennreal_ofReal
  have hXY : AEMeasurable (fun y => E δ * E (H y ^ (-p) * (f y / H y) ^ (2 + η)) +
      E (1 / c ^ 3 / ℓ ^ 3) * E (H y ^ (-p))) ((μ).restrict S) := hX.add hY
  rw [hi,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_left' hX,
    ← lintegral_add_left' hXY]
  refine setLIntegral_mono' hm fun y hy => ?_
  have hc' := hc.1
  have hℓ' := hℓ.1
  have ht (j) : 0 < t j := div_pos (mul_pos hc' hℓ') (pow_pos two_pos j)
  let B := fun j => t j ^ (-(p + η)) * (if H y < 2 * t j ∧ δ ≤ f y then f y ^ 2 / t j ^ 2 else 0)
  have hB (j) (_ : j ∈ Finset.range N) : 0 ≤ B j := by
    refine mul_nonneg (Real.rpow_nonneg (ht j).le _) ?_
    split <;> positivity
  have hsum : E (∑ j ∈ Finset.range N, B j) = ∑ j ∈ Finset.range N, Q j y := by
    rw [ENNReal.ofReal_sum_of_nonneg hB]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [B]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (ht j).le _)]
    by_cases h : H y < 2 * t j ∧ δ ≤ f y
    · have h' : y ∈ T j := ⟨hy,h⟩
      simp only [Q,ite_eq_left h,indicator_of_mem h']
    have h' : y ∉ T j := fun hmem => h hmem.2
    simp only [Q,ite_eq_right h,ENNReal.ofReal_zero,indicator_of_notMem h']
  refine (ENNReal.ofReal_le_ofReal
    (tube_rev_split hp hη hd hc hℓ (hH y hy) (hf y hy) (hN y hy))).trans ?_
  refine ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)) ?_)
  · exact (ENNReal.ofReal_mul hd.1.le).le
  · exact (ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / c ^ 3 / ℓ ^ 3)).le
  · rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    exact (congrArg (E ((2 : ℝ) ^ (p + 3)) * ·) hsum).le

end RemovableSingularityLean.OneSidedCurvature
