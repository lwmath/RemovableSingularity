/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathRadii
public import RemovableSingularityLean.Weights.BandPathRec
public import RemovableSingularityLean.Weights.BandNormalDerivative
import Mathlib.Tactic.Linarith

/-!
# Control of a continuous choice of normal along the lifted path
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

theorem band_path_normal (hs : embedded_surface S) (hp : proper_in S P₀)
    {q : ℝ → E3 → E3} (hf : ∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a)
    (hd : DifferentiableOn ℝ X I) (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * r₀) :
    ‖n (X 0) - n (X 1)‖ ≤ 2 * ℓ := by
  have hX : MapsTo X I S := fun t ht => (hf t ht).1.1.1
  have H (t) (ht : t ∈ I) : ∃ v, HasDerivWithinAt (n ∘ X) v I t ∧ ‖v‖ ≤ 2 * ℓ := by
    obtain ⟨hx,⟨hc,_,_,_,hp'⟩,_,hq,_,hm,he,hdq⟩ := hf t ht
    have hc' : DifferentiableAt ℝ (n ∘ q t) (X t) :=
      (show DifferentiableAt ℝ n (q t (X t)) by
        rw [hq]; exact hc.differentiableAt one_ne_zero).comp _ hdq.differentiableAt
    have ht' : Tendsto (q t) (𝓝 (X t)) (𝓝[S] (X t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hq] using hdq.continuousAt.tendsto,hm⟩
    have hg := (band_normal_derivative hs hx.1.1 hq hm hdq hc'
      ((ht'.eventually hp').mono fun _ h => h.1)).1
    have hT : Tendsto X (𝓝[I] t) (𝓝[S] (X t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hd t ht).continuousWithinAt,
        Filter.mem_of_superset self_mem_nhdsWithin (fun _ hu => hX hu)⟩
    refine ⟨_,(hc'.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht).hasDerivWithinAt)
      |>.congr_of_eventuallyEq_of_mem ?_ ht,?_⟩
    · filter_upwards [hT.eventually he] with u hu
      exact congrArg n hu.symm
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hg (hv t ht) (norm_nonneg _) ((norm_nonneg _).trans hg))).trans ?_
    have hr := (band_path_radii hp hX hd hℓ hu hv ht).2.1
    have hn : 0 ≤ gapBaseCurvature S (X t) := Real.sqrt_nonneg _
    have hb := (le_div_iff₀ (by linarith only [hn] : 0 < 1 + gapBaseCurvature S (X t))).mp
      (cappedRadius_le_reciprocal hx.1.1 (‖X t‖ / 100))
    have hR : 0 ≤ r₀ := ENNReal.toReal_nonneg
    have hc₀ : gapBaseCurvature S (X t) * r₀ ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + gapBaseCurvature S (X t)
        from add_nonneg zero_le_one hn),hb,hR]
    rw [mul_comm ℓ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc₀ hℓ
  choose! v hdv hb using H
  have h := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le hdv hb
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simpa only [Function.comp_apply,zero_sub,norm_neg,norm_one,mul_one] using h

end RemovableSingularityLean.Weights
