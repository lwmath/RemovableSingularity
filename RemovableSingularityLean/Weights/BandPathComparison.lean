/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathDifferential
public import RemovableSingularityLean.Weights.BandPathRadii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Initial and transported scales on a lifted list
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

theorem band_path_comparison (hx : 0 < ‖x‖) (hz : 0 < ‖z‖)
    (h : ‖x - z‖ ≤ 1/2 * ‖x‖)
    (hr : cappedRadius S (‖x‖ / 100) x ≤ 2 * cappedRadius S (‖z‖ / 100) z) :
    relativeCurvatureRadius S x ≤ 4 * relativeCurvatureRadius S z := by
  have hn : ‖z‖ ≤ 2 * ‖x‖ := by
    linarith only [norm_le_norm_sub_add z x, norm_sub_rev x z,h,hx]
  rw [relativeCurvatureRadius,relativeCurvatureRadius,← mul_div_assoc,div_le_div_iff₀ hx hz]
  have h₀ : 0 ≤ cappedRadius S (‖x‖ / 100) x := ENNReal.toReal_nonneg
  linarith only [mul_le_mul_of_nonneg_left hn h₀,mul_le_mul_of_nonneg_right hr hx.le]

theorem band_path_relative (hp : proper_in S P₀)
    {q : ℝ → E3 → E3} (hf : ∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a)
    (hd : DifferentiableOn ℝ X I) (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * r₀) (ht : t ∈ I) :
    relativeCurvatureRadius S (X 0) ≤ 4 * relativeCurvatureRadius S (X t) := by
  have hX : MapsTo X I S := fun u h => (hf u h).1.1.1
  have hx : 0 < ‖X 0‖ := (hf 0 (left_mem_Icc.mpr zero_le_one)).1.1.2.1
  obtain ⟨hb,hr,_⟩ := band_path_radii hp hX hd hℓ hu hv ht
  have hc : r₀ ≤ ‖X 0‖ :=
    (cappedRadius_le_cap (by positivity : 0 ≤ ‖X 0‖ / 100) S (X 0)).trans (by linarith only [hx])
  exact band_path_comparison hx (hf t ht).1.1.2.1
    (hb.trans (mul_le_mul hu hc ENNReal.toReal_nonneg (by norm_num))) hr

theorem band_path_map (hf : bandPathFrame S M δ i x p n s a)
    {j : ℝ} (hj : j ∈ s) :
    let f := bandHit p (n ∘ p) (fun k => a k ∘ p) j
    ContDiffAt ℝ 1 f x ∧ (∀ᶠ z in 𝓝 x, f z ∈ S) ∧ f x ∈ countDomain S M δ i := by
  intro f
  obtain ⟨hx,⟨hn,_,_,ha,hv⟩,hu,hpx,hpc,hm,_,_⟩ := hf
  have ht : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hpc.continuousAt.tendsto,hm⟩
  have h₁ := (show ContDiffAt ℝ 1 (a j) (p x) by rw [hpx]; exact ha _ hj).comp x hpc
  have h₂ := (show ContDiffAt ℝ 1 n (p x) by rwa [hpx]).comp x hpc
  have hr : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  refine ⟨hpc.add ((h₁.mul (hpc.norm ℝ (norm_pos_iff.mp hr))).smul h₂),
    (ht.eventually hv).mono fun _ h => h.2.2.1 _ hj,?_⟩
  simpa only [f,bandHit,Function.comp_apply,hpx] using hu j hj


end RemovableSingularityLean.Weights
