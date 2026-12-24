/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMassCost
public import RemovableSingularityLean.Weights.BandPathRatio
public import RemovableSingularityLean.Weights.BandPathPrevious
public import RemovableSingularityLean.Weights.BandPathRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hölder change of the lifted mass gradient from the hit differential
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

theorem band_path_mass_change (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hd : ∀ i, 0 < δ i) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ {X : ℝ → E3} {q : ℝ → E3 → E3}
      {n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {ℓ γ η C D B θ : ℝ} {W : E3 → ℝ},
      bandPathModulus S (countDomain S M δ i) (bandZ S W 0) γ η C →
      (∀ y ∈ countDomain S M δ i, relativeCurvatureRadius S y * ‖bandZ S W 0 y‖ ≤ B) →
      |θ| ≤ 1 → γ ≤ 1 → 4 * ℓ ≤ η →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (q t) n s a) →
      DifferentiableOn ℝ X I → 0 < ℓ → ℓ ≤ 1/8 →
      (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0)) →
      ∀ j ∈ s, (∀ t ∈ I, |a j (X t)| ≤ bandIntermediate (δ (i+1)*M)) →
      let f := fun t => bandHit (q t) (n ∘ q t) (fun k => a k ∘ q t) j
      let V := fun t => bandPatchV S W θ (q t) n a (X t) j
      ‖fderiv ℝ (f 0) (X 0) - fderiv ℝ (f 1) (X 1)‖ ≤ D * ℓ^γ →
      relativeCurvatureRadius S (X 0) * ‖V 0 - V 1‖ ≤
        (20*(4*B) + 2*(D*(4*B) + 2*(4*C*4^γ)) + 6) * ℓ^γ := by
  filter_upwards [band_path_previous hs h hd N,band_path_ratio hs hp h hd N,
    band_path_transport hs h hd N,band_path_mass_bound hs h hd N] with M hm hr ht hb
  intro i hi X q n s a ℓ γ η C D B θ W hZ hB hθ hγ hη hf hX hℓ hu hv j hj ha f V hD
  let Y := fun t => bandPoint (X t) (n (X t)) (a j (X t))
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have o : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  have hd' : 0 ≤ relativeCurvatureRadius S (X 0) :=
    div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have he (t) (h : t ∈ I) : f t (X t) = Y t := by
    simp only [f,Y,bandHit,Function.comp_apply,(hf t h).2.2.2.1]
  obtain ⟨hy,_,_,hr'⟩ := ht i hi hf hX hℓ.le hv j hj ha
  have hQ (t) (h : t ∈ I) : ‖fderiv ℝ (f t) (X t)‖ ≤ 2 :=
    (hb i hi _ _ _ _ _ (hf t h) j hj (ha t h)).2.1
  have heq (t) (h : t ∈ I) : V t =
      (‖X t‖ / ‖Y t‖) • (fderiv ℝ (f t) (X t)).adjoint (bandZ S W 0 (Y t)) -
      θ • bandR S (X t) := by
    have H := band_mass_adjoint (S := S) (W := W) (f := f t) (x := X t)
      (by rw [he t h]; exact (hy h).1.2.1)
    rw [he t h] at H
    exact congrArg (· - θ • bandR S (X t)) H
  have hold := hm i hi hZ hf hX hℓ hη hv j hj ha
  obtain ⟨h₁,h₂⟩ := hr i hi hf hX hℓ.le hu hv j hj ha
  have hR := (band_path_radial hs hp hf hX hℓ.le (by linarith only [hu]) hv).1
  rw [heq 0 z,heq 1 o]
  refine band_mass_cost hd' hθ hℓ (by linarith only [hu]) hγ h₁ h₂ (hQ 0 z) (hQ 1 o)
    hD ?_ hold hR
  refine (mul_le_mul_of_nonneg_right hr' (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB _ (hy z)) (by norm_num)


end RemovableSingularityLean.Weights
