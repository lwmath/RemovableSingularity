/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Operator norm of the tangent projection change along the path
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

theorem band_path_projection (hs : embedded_surface S) (hp : proper_in S P₀)
    {q : ℝ → E3 → E3} (hf : ∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a)
    (hd : DifferentiableOn ℝ X I) (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * r₀) :
    let P := fun t => svProj (gapBaseNormal S (X t) (X t))
    ‖P 0‖ ≤ 1 ∧ ‖P 1‖ ≤ 1 ∧ ‖P 0 - P 1‖ ≤ 4 * ℓ := by
  intro P
  have hh (t) (ht : t ∈ I) : ‖P t‖ ≤ 1 ∧ ‖n (X t)‖ = 1 ∧ P t = svProj (n (X t)) := by
    have H := norm_gapBaseNormal hs (hf t ht).1.1.1
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; exact tube_proj_le H w,?_⟩
    have hw := ((hf t ht).2.1.2.2.2.2.self_of_nhdsWithin (hf t ht).1.1.1).1
    unfold P
    rcases hw with h|h
    · exact ⟨h ▸ H,by rw [h]⟩
    refine ⟨by rwa [h,norm_neg] at H,?_⟩
    rw [h]
    ext a : 1
    change a - ⟪-n (X t),a⟫ • -n (X t) = a - ⟪n (X t),a⟫ • n (X t)
    rw [inner_neg_left,neg_smul,smul_neg,neg_neg]
  obtain ⟨h₀,hn₀,he₀⟩ := hh 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨h₁,hn₁,he₁⟩ := hh 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨h₀,h₁,ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hw'.ne']
  have hb : ‖(P 0 - P 1) (‖w‖⁻¹ • w)‖ ≤ 4 * ℓ := by
    rw [sub_apply,he₀,he₁]
    exact (band_projection_change hn₀ hn₁ hunit).trans
      (by linarith only [band_path_normal hs hp hf hd hℓ hu hv])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hw'] at hb
  exact hb.trans_eq (mul_comm _ _)


end RemovableSingularityLean.Weights
