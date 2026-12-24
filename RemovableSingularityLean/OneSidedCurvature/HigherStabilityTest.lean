/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
import RemovableSingularityLean.OneSidedCurvature.HigherWeightApprox
import RemovableSingularityLean.OneSidedCurvature.HigherCutoffApprox
import RemovableSingularityLean.OneSidedCurvature.HigherStabilityLimit
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Testing stability with a power of the curvature weight

§2 and §4. The input inequality tests only compactly
supported ambient C¹ functions. No smoothness of the weight or choice
of a global unit normal is needed for this step.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory Filter LocalGeometry
open scoped ENNReal ContDiff Topology

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem higher_stability_test {F : E3 → E3 → ℝ} {S U : Set E3} {ζ : E3 → ℝ}
    {L : E3 → E3} {η Cs : ℝ} (hCs : 0 < Cs) (hη : 0 < η) (hs : embedded_surface S)
    (hp : proper_in S U) (hζ : ContDiff ℝ 1 ζ) (hk : HasCompactSupport ζ)
    (hu : tsupport ζ ⊆ U)
    (hL : ∀ A : HigherFluxChart F S, ∀ᵐ z ∂(μ).restrict (S ∩ A.O), L z = A.L z) :
    let V := higherSurfaceV F S
    let K := S ∩ tsupport ζ
    let κ := gapBaseCurvature S
    μ K < ⊤ → MemLp L 2 ((μ).restrict K) → ContinuousOn V K → (∀ x ∈ K, 0 < V x) →
    (∀ x ∈ K, ∃ A : HigherFluxChart F S, x ∈ A.O) →
    (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in S ∩ U, κ x ^ 2 * φ x ^ 2 ∂μ) ≤
        Cs * (∫ x in S ∩ U, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) →
    (∫⁻ x in S ∩ U, E (κ x ^ 2 * (V x ^ (η / 2) * ζ x) ^ 2) ∂μ) ≤
      E Cs * (∫⁻ x in S ∩ U, E (V x ^ η *
        (‖(η / 2 * ζ x) • L x + gapBaseGradient S ζ x‖ ^ 2 + ζ x ^ 2)) ∂μ) := by
  intro V K κ hm hl hv hV hcov hstab
  have hc : IsCompact K := hp.isCompact_inter hk hu
  have hks : K ⊆ S := inter_subset_left
  have hsub : K ⊆ S ∩ U := inter_subset_inter (Subset.refl _) hu
  have he : ((μ).restrict (S ∩ U)).restrict (tsupport ζ) = (μ).restrict K := by
    rw [Measure.restrict_restrict (isClosed_tsupport ζ).measurableSet]
    exact congrArg (μ).restrict (Set.ext fun x => ⟨fun h => ⟨h.2.1,h.1⟩,
      fun h => ⟨h.2,hsub h⟩⟩)
  let α := η / 2
  let w := fun x => V x ^ α
  let T := fun x => (α * w x) • L x
  have hα : 0 ≤ α := (half_pos hη).le
  have hw : ContinuousOn w K := hv.rpow_const (fun _ _ => Or.inr hα)
  obtain ⟨φ,hφ,hkφ,ht,ht'⟩ := higher_weight_approx hα hs hc hks hm hζ hv hcov hL
  have hineq (n) : (∫ x in K, κ x ^ 2 * φ n x ^ 2 ∂μ) ≤
      Cs * (∫ x in K, ‖gapBaseGradient S (φ n) x‖ ^ 2 + φ n x ^ 2 ∂μ) := by
    have hz (x) (hx : x ∉ tsupport ζ) : φ n x = 0 ∧ gapBaseGradient S (φ n) x = 0 := by
      have hz' := mt (@hkφ n x) hx
      have h := notMem_tsupport_iff_eventuallyEq.mp hz'
      exact ⟨image_eq_zero_of_notMem_tsupport hz',by
        simp [gapBaseGradient, gapTangentialGradient, gradientWithin, h.fderivWithin_eq_of_nhds]⟩
    rw [← he, setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ζ)
      (fun x hx => by simp [(hz x hx).1]), setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ζ)
      (fun x hx => by simp [(hz x hx).1,(hz x hx).2])]
    exact hstab _ (hφ n) (hk.of_isClosed_subset (isClosed_tsupport _) (hkφ n)) ((hkφ n).trans hu)
  have htL : MemLp T 2 ((μ).restrict K) :=
    (higher_cutoff_memLp hc hm (continuousOn_const (c := α) |>.mul hw) ∞).smul hl
  have hW : MemLp (w • gapBaseGradient S ζ + ζ • T) 2 ((μ).restrict K) :=
    ((higher_cutoff_memLp hc hm hw ∞).smul
      (higher_cutoff_memLp hc hm ((higher_gradient_continuous hs hζ).mono hks) 2)).add
        ((higher_cutoff_memLp hc hm hζ.continuous.continuousOn ∞).smul htL)
  have h := higher_stability_limit hCs hs hc hks
    (fun n => higher_cutoff_memLp hc hm (hφ n).continuous.continuousOn 2)
    (fun n => higher_cutoff_memLp hc hm ((higher_gradient_continuous hs (hφ n)).mono hks) 2)
    (higher_cutoff_memLp hc hm (hw.mul hζ.continuous.continuousOn) 2) hW ht ht' hineq
  have hleft : Function.support (fun x => E (κ x ^ 2 * (V x ^ (η / 2) * ζ x) ^ 2)) ⊆
      tsupport ζ := by
    intro x h'
    by_contra hx
    exact h' (by simp [image_eq_zero_of_notMem_tsupport hx])
  rw [← setLIntegral_eq_of_support_subset hleft, he]
  refine h.trans (mul_le_mul_right (le_trans (le_of_eq ?_) (lintegral_mono_set hsub)) _)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  have hw' : w x ^ 2 = V x ^ η := by
    rw [sq, show w x = V x ^ (η / 2) from rfl, ← Real.rpow_add (hV x hx), add_halves]
  have hg : w x • gapBaseGradient S ζ x + ζ x • T x =
      w x • ((η / 2 * ζ x) • L x + gapBaseGradient S ζ x) := by
    rw [smul_add, add_comm]
    unfold T α
    rw [smul_smul, smul_smul]
    ring_nf
  change E (‖w x • gapBaseGradient S ζ x + ζ x • T x‖ ^ 2 + (w x * ζ x) ^ 2) = _
  rw [hg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hw', mul_add]

end RemovableSingularityLean.OneSidedCurvature
