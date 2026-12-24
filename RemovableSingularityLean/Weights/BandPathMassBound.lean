/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathComparison
public import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
public import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform bound on the mass field and speed of every lifted sheet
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

theorem band_path_mass_bound (hs : embedded_surface S) (h : bandNeighbors S)
    (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x p n s a,
      bandPathFrame S M δ i x p n s a → ∀ j ∈ s, |a j x| ≤ bandIntermediate (δ (i+1)*M) →
      let f := bandHit p (n ∘ p) (fun k => a k ∘ p) j
      let r := fun y : E3 => cappedRadius S (‖y‖ / 100) y
      r x ≤ 2 * r (f x) ∧ ‖fderiv ℝ f x‖ ≤ 2 ∧
      ∀ (W : E3 → ℝ) (θ B : ℝ), |θ| ≤ 1 →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      relativeCurvatureRadius S x * ‖bandPatchV S W θ p n a x j‖ ≤ 12 * B + 5 := by
  filter_upwards [band_path_differential hs h hd N (by norm_num : (0:ℝ) < 1/2)] with M hm
  intro i hi x p n s a hf j hj ht f r
  obtain ⟨hdist,hr,hQ⟩ := hm i hi x p n s a hf j hj ht
  obtain ⟨hc,hmem,hprior⟩ := band_path_map hf hj
  have hx := hf.1
  have h₀ : 0 < ‖x‖ := hx.1.2.1
  have hs' : 0 < r x := cappedRadius_pos hs (by positivity) hx.1.1
  have hr' : r x ≤ 2 * r (f x) := by
    have H : 1/2 ≤ r (f x) / r x := by linarith only [(abs_le.mp hr).1]
    linarith only [(le_div_iff₀ hs').mp H]
  have hu := norm_gapBaseNormal hs hx.1.1
  let Q := svProj (gapBaseNormal S x x)
  refine ⟨hr',?_,?_⟩
  · have hq : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact tube_proj_le hu v
    exact (norm_le_norm_sub_add _ Q).trans ((add_le_add hQ hq).trans (by norm_num))
  intro W θ B hθ hb
  have hh : ‖x - f x‖ ≤ 1/2 * ‖x‖ := by rw [norm_sub_rev]; exact hdist
  have hratio := band_path_comparison h₀ hprior.1.2.1 hh hr'
  let d := relativeCurvatureRadius S x
  have hd₀ : 0 < d := div_pos hs' h₀
  have hd₁ : d ≤ 1 := (div_le_iff₀ h₀).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [h₀]))
  let Z := bandZ S W θ (f x)
  have hZ : d * ‖Z‖ ≤ 4 * B := by
    refine (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ hprior) (by norm_num)
  have herr := band_hit_error hs hx.1.1 h₀ hprior.1.2.1 (hc.differentiableAt one_ne_zero)
    hmem (by norm_num : (0:ℝ) < 1/2) le_rfl hdist hQ W θ
  let V := bandPatchV S W θ p n a x j
  have H : ‖V‖ ≤ 4 * (1/2) * ‖Z‖ + |θ| * (10 * (1/2)) + ‖Z‖ :=
    (norm_le_norm_sub_add V (Q Z)).trans (add_le_add herr (tube_proj_le hu _))
  refine (mul_le_mul_of_nonneg_left H hd₀.le).trans ?_
  linarith only [hZ,(mul_le_of_le_one_left (abs_nonneg θ) hd₁).trans hθ]


end RemovableSingularityLean.Weights
