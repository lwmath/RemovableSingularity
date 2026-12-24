/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathMassBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of the old gradient along the actual path of a hit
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

theorem band_path_transport (hs : embedded_surface S) (h : bandNeighbors S)
    (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {X : ℝ → E3} {q : ℝ → E3 → E3}
      {n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {ℓ : ℝ},
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a) →
      DifferentiableOn ℝ X I → 0 ≤ ℓ →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      ∀ j ∈ s, (∀ t ∈ I, |a j (X t)| ≤ bandIntermediate (δ (i+1)*M)) →
      let Y := fun t => bandPoint (X t) (n (X t)) (a j (X t))
      MapsTo Y I (countDomain S M δ i) ∧ DifferentiableOn ℝ Y I ∧
      (∀ t ∈ I, ‖derivWithin Y I t‖ ≤ 4 * ℓ * cappedRadius S (‖Y 0‖ / 100) (Y 0)) ∧
      relativeCurvatureRadius S (X 0) ≤ 4 * relativeCurvatureRadius S (Y 0) := by
  filter_upwards [band_path_mass_bound hs h hd N,
    band_path_differential hs h hd N (by norm_num : (0:ℝ) < 1/2)] with M hm hdif
  intro i hi X q n s a ℓ hf hX hℓ hv j hj ht Y
  have h₀ : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have hY : MapsTo Y I (countDomain S M δ i) := fun t h => (hf t h).2.2.1 _ hj
  let f := fun t => bandHit (q t) (n ∘ q t) (fun k => a k ∘ q t) j
  have he (t) (h : t ∈ I) : f t (X t) = Y t := by
    simp only [f,Y,bandHit,Function.comp_apply,(hf t h).2.2.2.1]
  have hr := (hm i hi _ _ _ _ _ (hf 0 h₀) j hj (ht 0 h₀)).1
  change cappedRadius S (‖X 0‖ / 100) (X 0) ≤ 2 * cappedRadius S (‖f 0 (X 0)‖ / 100) (f 0 (X 0)) at hr
  rw [he 0 h₀] at hr
  have hD (t) (h : t ∈ I) : HasDerivWithinAt Y
      (fderiv ℝ (f t) (X t) (derivWithin X I t)) I t := by
    have hc : ContDiffAt ℝ 1 (f t) (X t) := (band_path_map (hf t h) hj).1
    have hT : Tendsto X (𝓝[I] t) (𝓝[S] (X t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hX t h).continuousWithinAt,
        Filter.mem_of_superset self_mem_nhdsWithin (fun u hu => (hf u hu).1.1.1)⟩
    refine ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t
      (hX t h).hasDerivWithinAt).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [hT.eventually (hf t h).2.2.2.2.2.2.1] with u hu
    simp only [Y,f,Function.comp_apply,bandHit,hu]
  refine ⟨hY,fun t h => (hD t h).differentiableWithinAt,?_,?_⟩
  · intro t h
    rw [(hD t h).derivWithin (uniqueDiffOn_Icc zero_lt_one t h)]
    have hb : ‖fderiv ℝ (f t) (X t)‖ ≤ 2 := (hm i hi _ _ _ _ _ (hf t h) j hj (ht t h)).2.1
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hb (hv t h) (norm_nonneg _) zero_le_two)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hℓ) zero_le_two).trans_eq
      (by ring)
  refine band_path_comparison (hf 0 h₀).1.1.2.1 (hY h₀).1.2.1 ?_ hr
  rw [norm_sub_rev,← he 0 h₀]
  exact (hdif i hi _ _ _ _ _ (hf 0 h₀) j hj (ht 0 h₀)).1


end RemovableSingularityLean.Weights
