/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeRay
public import RemovableSingularityLean.Weights.BandSameLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Every actual normal label in the interior comes from the cube

§6. Work with the orientation of the counting frame,
which may be opposite to the upward normal used in the comparison.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem band_vertical_short {A : Set ℝ} {f τ : ℝ → ℝ} {r q : ℝ}
    (hr : r ∈ A) (hf : StrictMonoOn f A) (ht : τ r = 0)
    (hq : q ≤ 1/2) (hgap : ∀ i ∈ A, ∀ j ∈ A, i < j →
      |(τ j-τ i)-(f j-f i)| ≤ q*(f j-f i)) :
    ∀ i ∈ A, |f i-f r| ≤ 2*|τ i| := by
  intro i hi
  rcases lt_trichotomy i r with h|rfl|h
  · have hu := hf hi hr h
    have H := (abs_le.mp (hgap i hi r hr h)).1
    rw [ht] at H
    rw [abs_of_neg (sub_neg.mpr hu)]
    linarith only [H,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hu.le),
      neg_le_abs (τ i)]
  · simp
  have hu := hf hr hi h
  have H := (abs_le.mp (hgap r hr i hi h)).1
  rw [ht] at H
  rw [abs_of_pos (sub_pos.mpr hu)]
  linarith only [H,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hu.le),le_abs_self (τ i)]

theorem band_cube_match {S : Set E3} {c e : E3} {j : Plane →ₗᵢ[ℝ] E3}
    {a L p t : ℝ} {u : Fin 3 → ℝ} {v : ℝ → Plane → ℝ}
    (ha : 0 < a) (hv : bandCommonList S c e a L j v)
    (hcover : ∀ z ∈ S, bandCube p t u z = bandCube p t u c →
      ∃ s ∈ bandAtoms S c e L, |s| ≤ L/8 ∧
        ∃ y ∈ ball (0:Plane) (1/4), c + a • (j y + v s y • e) = z)
    {r : ℝ} {y w : Plane} {b q σ : ℝ} {τ : ℝ → ℝ}
    {M : ℝ} {δ : ℕ → ℝ} {l : ℕ} {P n : E3 → E3} {s : Finset ℝ} {h : ℝ → E3 → ℝ}
    (hy : y ∈ ball 0 (1/4)) (hr : r ∈ bandAtoms S c e L)
    (ht : τ r = 0) (hmono : StrictMonoOn τ (bandAtoms S c e L))
    (hq : q ≤ 1/2) (hgap : ∀ i ∈ bandAtoms S c e L, ∀ k ∈ bandAtoms S c e L, i < k →
      |(τ k-τ i)-(v k y-v i y)| ≤ q*(v k y-v i y)) :
    let x := c + a • (j y + v r y • e)
    let N := j w + b • e
    let T := bandLength (δ (l+1)*M)
    let V := {i ∈ bandAtoms S c e L |
      bandCube p t u (c + a • (j y + v i y • e)) = bandCube p t u c}
    0 < ‖x‖ → ‖N‖ = 1 → σ^2 = 1 → N = σ • n x →
    bandFrame S M δ l x P n s h →
    (∀ z, ‖x-z‖ ≤ 2*T*‖x‖ → bandCube p t u z = bandCube p t u c) →
    (∀ i ∈ bandAtoms S c e L, x + (a*τ i) • N ∈ S ∧
      ∀ k : ℝ, y + k • w ∈ ball 0 1 → v r y + k*b = v i (y + k • w) → k = τ i) →
    ∀ z ∈ s, ∃! i, i ∈ V ∧ z = σ*(a*τ i/‖x‖) := by
  intro x N T V hx hn hσ hN hf hint hh z hz
  have ho : StrictMonoOn (fun i => v i y) (bandAtoms S c e L) :=
    hv.2.2.2.2.2.2.2 _ (ball_subset_ball (by norm_num) hy)
  have hs := band_vertical_short hr ho ht hq hgap
  have hσ' : |σ| = 1 := by
    rw [← sqrt_sq_eq_abs,hσ,sqrt_one]
  let k := σ*z*‖x‖/a
  have he : a*k = σ*z*‖x‖ := mul_div_cancel₀ _ ha.ne'
  have hz' := (hf.2.2.2.2.2.2.2.2.1 z).mp hz
  rw [hf.1] at hz'
  have hR : |a*k| ≤ T*‖x‖ := by
    rw [he,abs_mul,abs_mul,hσ',one_mul,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hz'.1 (norm_nonneg _)
  have hmem : x + (a*k) • N ∈ S := by
    rw [he,hN,smul_smul,show σ*z*‖x‖*σ = z*‖x‖ by
      calc
        _ = σ^2*(z*‖x‖) := by ring
        _ = _ := by rw [hσ,one_mul]]
    exact hz'.2
  obtain ⟨i,hi,hi'⟩ := (band_cube_ray (y := y) (r := r) (R := T*‖x‖) (τ := τ) ha hv hcover hn
    (fun z hz => hint z (by rwa [mul_assoc])) (fun i hi =>
      ⟨(hh i hi).1,hs i hi,(hh i hi).2⟩) k hR).mp hmem
  have heq : z = σ*(a*τ i/‖x‖) := by
    rw [← hi',he,mul_div_cancel_right₀ _ hx.ne',← mul_assoc,← sq,hσ,one_mul]
  refine ⟨i,⟨hi,heq⟩,?_⟩
  rintro j' ⟨hj,hj'⟩
  have hσ₀ : σ ≠ 0 := abs_pos.mp (by rw [hσ'];norm_num)
  exact hmono.injOn hj.1 hi.1 (mul_left_cancel₀ ha.ne'
    ((div_left_inj₀ hx.ne').mp (mul_left_cancel₀ hσ₀ (hj'.symm.trans heq))))

end RemovableSingularityLean.Weights
