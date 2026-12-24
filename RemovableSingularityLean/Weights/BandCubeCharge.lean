/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeMassArea
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for the faces after multiplying the final density

§6. The grid was selected before the
additional even factor. Compare both moments on that same grid
and keep the current moment on the right.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_cube_charge {S A B V : Set E3} {W P q : E3 → ℝ}
    (hA : MeasurableSet A) (ha : A ⊆ S) (hB : MeasurableSet B) (hV : MeasurableSet V)
    (hd : ∀ x ∈ A, 0 ≤ relativeCurvatureRadius S x)
    (hw : ∀ x ∈ A, 0 ≤ W x * P x)
    {K τ t : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (ht : 0 ≤ t)
    (hq : ∀ x ∈ A, K⁻¹ ≤ q x ∧ q x ≤ K) :
    let ν := bandCubeMass S A W P
    let w := A.indicator (fun x => ‖x‖ ^ (-2 : ℝ) * P x * W x)
    let r := fun x => 1 / (relativeCurvatureRadius S x)^2
    let d := fun x => w x * r x
    let f := fun x => (w x * q x) * r x
    IsFiniteMeasure ν → ν Vᶜ ≤ ENNReal.ofReal τ + ENNReal.ofReal τ →
    ν.real B ≤ t*ν.real univ →
    AEStronglyMeasurable d ((μ).restrict S) → AEStronglyMeasurable f ((μ).restrict S) →
      IntegrableOn f S μ ∧ (∫ x in S \ V, f x ∂μ) ≤ 2*K*τ ∧
        (∫ x in S ∩ B, f x ∂μ) ≤ K^2*t*(∫ x in S, f x ∂μ) := by
  intro ν w r d f hf htail hface hm hm'
  obtain ⟨hi,he⟩ := band_cube_mass_area hA ha hd hw hf hm
  have cmp (x) : 0 ≤ f x ∧ f x ≤ K*d x ∧ d x ≤ K*f x := by
    by_cases hx : x ∈ A
    · have hq₀ := (inv_pos.mpr hK).trans_le (hq x hx).1
      have hw₀ : 0 ≤ w x := by
        unfold w
        rw [indicator_of_mem hx,mul_assoc,mul_comm (P x)]
        exact mul_nonneg (rpow_nonneg (norm_nonneg _) _) (hw x hx)
      have hd₀ : 0 ≤ d x := mul_nonneg hw₀ (by unfold r; positivity)
      have heq : f x = q x * d x := by unfold f d;ring
      rw [heq]
      exact ⟨mul_nonneg hq₀.le hd₀,mul_le_mul_of_nonneg_right (hq x hx).2 hd₀,
        by
          rw [← mul_assoc,mul_comm K]
          exact le_mul_of_one_le_left hd₀ ((inv_le_iff_one_le_mul₀ hK).mp (hq x hx).1)⟩
    simp only [f,d,w,indicator_of_notMem hx,zero_mul,mul_zero,le_refl,and_self]
  have hi' : IntegrableOn f S μ := (hi.const_mul K).mono' hm'
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (cmp x).1]
      exact (cmp x).2.1)
  have bound (U : Set E3) (hu : MeasurableSet U) :
      (∫ x in S ∩ U, f x ∂μ) ≤ K*ν.real U := by
    rw [← he U hu,← integral_const_mul]
    exact integral_mono (hi'.mono_set inter_subset_left) ((hi.mono_set inter_subset_left).const_mul K)
      (fun x => (cmp x).2.1)
  have low : ν.real univ ≤ K*(∫ x in S, f x ∂μ) := by
    rw [← he univ MeasurableSet.univ,inter_univ,← integral_const_mul]
    exact integral_mono hi (hi'.const_mul K) fun x => (cmp x).2.2
  refine ⟨hi',?_,?_⟩
  · have htail' : ν.real Vᶜ ≤ τ + τ := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) htail
      rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hτ] at h
    exact (bound _ hV.compl).trans ((mul_le_mul_of_nonneg_left htail' hK.le).trans_eq (by ring))
  exact (bound B hB).trans ((mul_le_mul_of_nonneg_left
    (hface.trans (mul_le_mul_of_nonneg_left low ht)) hK.le).trans_eq (by ring))

end RemovableSingularityLean.Weights
