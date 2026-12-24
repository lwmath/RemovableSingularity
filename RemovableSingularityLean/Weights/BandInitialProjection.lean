/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathRadii
public import RemovableSingularityLean.Weights.BandNormalDerivative
public import RemovableSingularityLean.LocalGeometry.TSTransitionBase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tangent projection estimates without a common list or a global normal
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

theorem band_initial_projection (hs : embedded_surface S) (hp : proper_in S P₀)
    (hX : MapsTo X I S) (hd : DifferentiableOn ℝ X I) (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * r₀) (hw : ‖v‖ = 1) :
    let P := fun t => svProj (gapBaseNormal S (X t) (X t)) v
    ‖P 0 - P 1‖ ≤ 4 * ℓ := by
  intro P
  have H (t) (ht : t ∈ I) : ∃ w, HasDerivWithinAt P w I t ∧ ‖w‖ ≤ 4 * ℓ := by
    obtain ⟨f,hf,he⟩ := exists_tangent_equation hs (hX ht)
    let N := gapLocalNormal f
    let V := gapTangentialShape S N (X t) (derivWithin X I t)
    have hN : HasDerivWithinAt (N ∘ X) V I t :=
      (hasFDerivWithinAt_gapLocalNormal_shape (hX ht) hf).comp_hasDerivWithinAt t
        (hd t ht).hasDerivWithinAt hX
    have hn : ‖N (X t)‖ = 1 := (gap_local_normal_eventually hf).self_of_nhds.2.1
    have hV : ‖V‖ ≤ 2*ℓ := by
      have h := norm_gapTangentialShape_le S (gapLocalNormal f) (X t) (derivWithin X I t)
      have h' : ‖V‖ ≤ gapBaseCurvature S (X t) * ‖derivWithin X I t‖ := by
        unfold gapBaseCurvature
        rw [he]
        exact h
      have hr := (band_path_radii hp hX hd hℓ hu hv ht).2.1
      have ha : 0 ≤ gapBaseCurvature S (X t) := Real.sqrt_nonneg _
      have hb := (le_div_iff₀ (by linarith only [ha] : 0 < 1 + gapBaseCurvature S (X t))).mp
        (cappedRadius_le_reciprocal (hX ht) (‖X t‖ / 100))
      have hR : 0 ≤ r₀ := ENNReal.toReal_nonneg
      have h₀ : gapBaseCurvature S (X t) * r₀ ≤ 2 := by
        linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + gapBaseCurvature S (X t)
          from add_nonneg zero_le_one ha),hb,hR]
      refine (h'.trans (mul_le_mul_of_nonneg_left (hv t ht) ha)).trans ?_
      rw [mul_comm ℓ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₀ hℓ
    have hd' := ((innerSL ℝ v).hasFDerivAt.comp_hasDerivWithinAt t hN).smul hN
    refine ⟨_,(hd'.const_sub v).congr_of_eventuallyEq_of_mem ?_ ht,?_⟩
    · filter_upwards [self_mem_nhdsWithin,
        (hd t ht).continuousWithinAt.tendsto.eventually (gap_local_normal_eventually hf)]
        with u hu hu'
      obtain ⟨g,hg,hg'⟩ := exists_tangent_equation hs (hX hu)
      change v - ⟪gapBaseNormal S (X u) (X u),v⟫ • gapBaseNormal S (X u) (X u) =
        v - ⟪v,gapLocalNormal f (X u)⟫ • gapLocalNormal f (X u)
      rw [hg',ts_flip_normal (hX hu) hg hu'.2.2.1,real_inner_comm v]
      split <;> simp
    rw [norm_neg]
    have h₁ : ‖⟪v,N (X t)⟫ • V‖ ≤ 2 * ℓ := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq (by rw [hn,hw,one_mul]))).trans hV
    have h₂ : ‖⟪v,V⟫ • N (X t)‖ ≤ 2 * ℓ := by
      rw [norm_smul,hn,mul_one]
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by rw [hw,one_mul]; exact hV)
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  choose! w hdw hb using H
  have h := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le hdw hb
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simpa only [zero_sub,norm_neg,norm_one,mul_one] using h


end RemovableSingularityLean.Weights
