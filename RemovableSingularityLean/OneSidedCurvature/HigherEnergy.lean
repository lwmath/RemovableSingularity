/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherEstimate
public import RemovableSingularityLean.Foundations.Variation
import RemovableSingularityLean.OneSidedCurvature.HigherAbsorb
import RemovableSingularityLean.OneSidedCurvature.HigherPower
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Higher integrability from the logarithmic test and tested stability

§4. This is the ambient C¹ test estimate
used in the unweighted bound. The two weak tests are hypotheses.
The power substitution, the two absorptions and finiteness needed to
cancel terms take place here for the actual surface measure.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff

local notation "E" => ENNReal.ofReal

private theorem higher_compare_power {q D a b u : ℝ} (hq : 0 < q) (hD : 0 < D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (h : a ≤ D * b) :
    a ^ q * u ^ q ≤ D ^ q * (b ^ q * u ^ q) := by
  rw [← mul_assoc, ← Real.mul_rpow hD.le hb]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h hq.le) (Real.rpow_nonneg hu _)

/-- The exponent threshold depends only on the two test constants and
the comparison of V with one plus curvature. L represents the weak
gradient of log V in both tests. -/
theorem higher_from_tested {C Cs D : ℝ} (hC : 0 < C) (hS : 0 < Cs) (hD : 0 < D) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η ∈ Ioo 0 η₀, ∃ B : ℝ, 0 < B ∧
      ∀ {S U : Set E3} {V : E3 → ℝ} {L : E3 → E3},
        let μ := surfaceMeasure E3
        let q := 2 + η
        let κ := gapBaseCurvature S
        embedded_surface S → proper_in S U → IsOpen U →
        (∀ x ∈ S ∩ U, 1 + κ x ≤ D * V x ∧ V x ≤ D * (1 + κ x)) →
        (∀ ζ : E3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ U →
          (∀ x, 0 ≤ ζ x) →
          let G := gapBaseGradient S ζ
          E η * (∫⁻ x in S ∩ U, E (V x ^ η * ζ x ^ 2 * ‖L x‖ ^ 2) ∂μ) ≤
            E C * (∫⁻ x in S ∩ U, E (V x ^ q * ζ x ^ 2) ∂μ) +
            E (C * η⁻¹) * (∫⁻ x in S ∩ U, E (V x ^ η * ‖G x‖ ^ 2) ∂μ) ∧
          (∫⁻ x in S ∩ U, E (κ x ^ 2 * (V x ^ (η / 2) * ζ x) ^ 2) ∂μ) ≤
            E Cs * (∫⁻ x in S ∩ U, E (V x ^ η *
              (‖(η / 2 * ζ x) • L x + G x‖ ^ 2 + ζ x ^ 2)) ∂μ)) →
        ∀ u : E3 → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U → (∀ x, 0 ≤ u x) →
          (∫⁻ x in S ∩ U, E ((1 + κ x) ^ q * u x ^ q) ∂μ) ≤
            E B * (∫⁻ x in S ∩ U, E (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ) := by
  obtain ⟨η₀, A, h₀, h₁, hA, hest⟩ := higher_weight_estimate hC hS hD
  refine ⟨η₀, h₀, h₁, ?_⟩
  intro η hη
  have hq : 0 < 2 + η := add_pos zero_lt_two hη.1
  have hd := Real.rpow_pos_of_pos hD (2 + η)
  obtain ⟨B, hB, hyoung⟩ := higher_young (mul_pos hd hA) hD hη.1 (hη.2.trans_le h₁)
  refine ⟨2 * B, by positivity, ?_⟩
  intro S U V L μ q κ hs hp ho hv htest u hu hk hU hn
  let F := fun x => (1 + κ x) ^ q * u x ^ q
  let R := fun x => ‖gapBaseGradient S u x‖ ^ q + u x ^ q
  change (∫⁻ x in S ∩ U, E (F x) ∂μ) ≤ E (2 * B) * (∫⁻ x in S ∩ U, E (R x) ∂μ)
  by_cases hr : (∫⁻ x in S ∩ U, E (R x) ∂μ) = ⊤
  · rw [hr, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hm : MeasurableSet (S ∩ U) := by
    have he : S ∩ U = closure S ∩ U := Subset.antisymm
      (inter_subset_inter subset_closure (Subset.refl _)) (fun _ hx => ⟨hp.2 hx, hx.2⟩)
    rw [he]
    exact isClosed_closure.measurableSet.inter ho.measurableSet
  obtain ⟨M, hM, hbound⟩ := higher_support_bound hq hs hp hk hU hn
  have hf : (∫⁻ x in S ∩ U, E (F x) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr)
      (higher_lintegral_scale hm hM hbound)
  let ζ := fun x => u x ^ (1 + η / 2)
  let X := fun x => V x ^ q * ζ x ^ 2
  have hκ (x) : 0 ≤ 1 + κ x := add_nonneg zero_le_one (gapBaseCurvature_nonneg S x)
  have hv₀ (x) (hx : x ∈ S ∩ U) : 0 ≤ V x :=
    nonneg_of_mul_nonneg_right ((hκ x).trans (hv x hx).1) hD
  have hcmp (x) (hx : x ∈ S ∩ U) : F x ≤ D ^ q * X x ∧ X x ≤ D ^ q * F x := by
    dsimp only [F, X, ζ]
    rw [higher_power_sq (hn x)]
    exact ⟨higher_compare_power hq hD (hκ x) (hv₀ x hx) (hn x) (hv x hx).1,
      higher_compare_power hq hD (hv₀ x hx) (hκ x) (hn x) (hv x hx).2⟩
  have hx : (∫⁻ x in S ∩ U, E (X x) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
      (higher_lintegral_scale hm hd.le (fun x h => (hcmp x h).2))
  obtain ⟨hz, hkz, hUz, hnz⟩ := higher_power_test hη.1 hu hk hU hn
  obtain ⟨hlog, hstab⟩ := htest ζ hz hkz hUz hnz
  have hW := hest hη.1 hη.2 (μ := μ) (L := L) (V := V) hs inter_subset_left hm hz hnz
    (fun x h => ⟨hv₀ x h, (hv x h).2⟩) hlog hstab hx
  have hg := mass_gradient_continuous (w := u) hs (show S ∩ U ⊆ S from inter_subset_left)
    (fun _ _ => hu.contDiffAt.contDiffWithinAt)
  have hR : AEMeasurable R (μ.restrict (S ∩ U)) :=
    ((hg.rpow_const (fun _ _ => Or.inr hq.le)).add
      (hu.continuous.continuousOn.rpow_const (fun _ _ => Or.inr hq.le))).aemeasurable hm
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  apply higher_half hf
  refine (higher_lintegral_scale hm hd.le (fun x h => (hcmp x h).1)).trans ?_
  refine (mul_le_mul_right hW _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hd.le]
  refine higher_lintegral_split hm (mul_pos hd hA).le (by norm_num) hB.le hR ?_
  intro x h
  exact hyoung hs h.1 ((hu.differentiable one_ne_zero x).differentiableWithinAt) (hn x) (hκ x)

end RemovableSingularityLean.OneSidedCurvature
