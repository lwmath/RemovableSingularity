/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFromStability
public import RemovableSingularityLean.OneSidedCurvature.TubeMarginCutoff
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import RemovableSingularityLean.OneSidedCurvature.WeightPower
import RemovableSingularityLean.OneSidedCurvature.WeightJet
import RemovableSingularityLean.OneSidedCurvature.WeightCutoff

/-!
# Weighted height test on the surface

§4. Fix the cutoff width before choosing the compact set.
The cutoff is supported within that distance and the derivative
bound is uniform over these sets.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal

theorem weight_test {p s t : ℝ} (hp : 0 < p) (hsp : 0 < s) (ht₀ : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K U : Set E3}, IsCompact K → IsOpen U → cthickening t K ⊆ U →
    ∃ T : Set E3, IsCompact T ∧ K ⊆ T ∧ T ⊆ cthickening t K ∧
      ∀ {S : Set E3} {H f : E3 → ℝ},
        let μ := surfaceMeasure E3
        embedded_surface S → proper_in S U → (∀ x ∈ S, 0 < H x) →
        (∀ x ∈ S, ContDiffAt ℝ 1 H x) → (∀ x ∈ S, ‖gapBaseGradient S H x‖ ≤ 2 * f x) →
        ∃ u : E3 → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
          (∀ x, 0 ≤ u x) ∧ (∀ x ∈ S ∩ K, u x ^ s = H x ^ (-p)) ∧
          (∫⁻ x in S ∩ U, E (‖gapBaseGradient S u x‖ ^ s + u x ^ s) ∂μ) ≤
            E C * (∫⁻ x in S ∩ T, E (H x ^ (-p) * (f x / H x) ^ s) ∂μ) +
            E C * (∫⁻ x in S ∩ U, E (H x ^ (-p)) ∂μ) := by
  obtain ⟨D,hD,hcut⟩ := tube_margin_cutoff
  obtain ⟨C,hC,hb⟩ := weight_power (div_pos hD ht₀).le hp hsp
  refine ⟨C,hC,?_⟩
  intro K U hk ho hku
  obtain ⟨χ,hc,hkχ,ht,hn,h₁,hl⟩ := hcut hk ht₀ (Set.Subset.refl _)
  have hkt : K ⊆ tsupport χ := fun x hx => subset_tsupport χ
    (show χ x ≠ 0 by rw [h₁ x hx]; exact one_ne_zero)
  refine ⟨tsupport χ,hkχ,hkt,ht,?_⟩
  have htu' : tsupport χ ⊆ U := ht.trans hku
  intro S H f μ hs hpr hH hh hf
  obtain ⟨u,hu,hku',htu,hnu,he⟩ := weight_cutoff hpr hc hkχ htu'
    (fun x => (hn x).1) hH hh (-p / s)
  refine ⟨u,hu,hku',htu.trans htu',hnu,?_,?_⟩
  · intro x hx
    simp only [he hx.1, h₁ x hx.2, one_mul, weight_power_eq (hH x hx.1) hsp]
  let T := tsupport χ
  let R := fun x => ‖gapBaseGradient S u x‖ ^ s + u x ^ s
  have hm := (measurableSet_gap_surface hs).inter (isClosed_tsupport χ).measurableSet
  have hsub : S ∩ T ⊆ S ∩ U := inter_subset_inter_right _ htu'
  have hr : (∫⁻ x in S ∩ U, E (R x) ∂μ) ≤ ∫⁻ x in S ∩ T, E (R x) ∂μ := by
    rw [← Set.inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict hm,
      ← lintegral_indicator hm]
    refine setLIntegral_mono' ((measurableSet_gap_surface hs).inter ho.measurableSet) ?_
    intro x hx
    by_cases hxt : x ∈ S ∩ T
    · exact le_of_eq (indicator_of_mem hxt (fun x => E (R x))).symm
    have hz := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport u from
      fun h => hxt ⟨hx.1,htu h⟩)
    have hg : gapBaseGradient S u x = 0 := by
      simp [gapBaseGradient,gapTangentialGradient,gradientWithin,
        (hz.filter_mono nhdsWithin_le_nhds).fderivWithin_eq_of_mem hx.1]
    simp [R,hg,show u x = 0 from hz.self_of_nhds,Real.zero_rpow hsp.ne']
  refine hr.trans (le_trans ?_ (add_le_add_right
    (mul_le_mul_right (lintegral_mono_set hsub) _) _))
  have hg : ContinuousOn H (S ∩ T) := fun x hx => (hh x hx.1).continuousAt.continuousWithinAt
  have ha := (hg.rpow_const (p := -p) (fun x hx => Or.inl (hH x hx.1).ne')).aemeasurable
    (μ := μ) hm
  rw [← one_mul (∫⁻ x in S ∩ T, E (R x) ∂μ), ← ENNReal.ofReal_one]
  refine higher_lintegral_split hm zero_le_one hC.le hC.le ha ?_
  intro x hx
  have hp' := hH x hx.1
  have hf' : 0 ≤ f x := nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (hf x hx.1)) zero_lt_two
  rw [one_mul]
  refine hb hp' (div_nonneg hf' hp'.le) (hnu x) ?_ (norm_nonneg _) ?_
  · rw [he hx.1]
    exact mul_le_of_le_one_left (by positivity) (hn x).2
  have hjet := weight_jet hs hx.1 (hc.differentiable one_ne_zero x)
    ((hh x hx.1).differentiableAt one_ne_zero) hp' (hn x) (hl x) (hf x hx.1) hp hsp
  have heq : u =ᶠ[𝓝[S] x] fun y => χ y * H y ^ (-p / s) :=
    by filter_upwards [self_mem_nhdsWithin] with y hy using he hy
  simpa only [gapBaseGradient,gapTangentialGradient,gradientWithin,
    heq.fderivWithin_eq_of_mem hx.1] using hjet

end RemovableSingularityLean.OneSidedCurvature
