/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the loss before normalization

§6. At the new ends keep the preceding interior. The
difference to the next core lies below the new cutoff, and
throughout the next defining region the preceding interpolant
already uses its full power.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}
variable {z : E3}
variable {η : ℝ} {φ : ℝ → ℝ}
variable {K : ℝ}

theorem band_shortening (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      let V := countInterior S M δ i ∩ countBand M (i+1)
      countDomain S M δ (i+1) ⊆ V ∧ V ⊆ countCore S M δ i ∧
      ∀ x ∈ V \ countCore S M δ (i+1), relativeCurvatureRadius S x ≤ bandCutoff (δ (i+1)*M) := by
  filter_upwards [band_domains hs hp h hd hstep N] with M hm
  intro i hi V
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨h0,_,hh⟩ := hm i hi x hx _ (Or.inl rfl)
    have he := hh 0 h0
    simp only [bandPoint,zero_mul,zero_smul,add_zero] at he
    refine ⟨⟨⟨hx.1.1,?_⟩,or_iff_not_imp_left.mpr he.2⟩,hx.1.2⟩
    obtain ⟨hr,hl,hu⟩ := hx.1.2
    rw [Nat.cast_succ] at hl hu
    exact ⟨hr,by linarith only [hl],by linarith only [hu]⟩
  · rintro x ⟨⟨⟨hs',hr,hl,hu⟩,hcut⟩,_⟩
    refine ⟨⟨hs',hr,by linarith only [hl],by linarith only [hu]⟩,hcut.imp_right ?_⟩
    have hc : 0 < bandCutoff (δ i*M) := exp_pos _
    intro h'
    linarith only [h',hc]
  rintro x ⟨⟨hx,hx'⟩,hnot⟩
  exact le_of_not_gt fun h' => hnot ⟨⟨hx.1.1,hx'⟩,Or.inr h'⟩

theorem band_full_previous (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η)
    (hx : x ∈ countDomain S M δ (i+1)) (W : E3 → ℝ) :
    bandMomentDensity S W φ η M δ i x = W x * relativeCurvatureRadius S x ^ (-(2 + η)) := by
  have ht : 0 < bandCutoff (δ (i+1)*M) := exp_pos _
  have hh := hx.2.resolve_left (by omega)
  have hz : 0 < relativeCurvatureRadius S x := by linarith only [ht,hh]
  rw [bandMomentDensity,band_psi_full hc hmon hl hr hη (by positivity)
    (by linarith only [ht,hh]),mul_assoc,← Real.rpow_add hz]
  rw [show (-2:ℝ) + -η = -(2+η) by ring]

end RemovableSingularityLean.Weights
