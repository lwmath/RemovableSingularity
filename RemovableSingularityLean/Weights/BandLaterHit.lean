/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTiltList
public import RemovableSingularityLean.Weights.BandGraphChord
public import RemovableSingularityLean.Weights.BandWeightComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Displacement of later hits in a chart centered at the first point

§6. The normal of the displaced center is estimated
using the gap of its own sheet from the central sheet. The width
of the larger list does not enter this estimate.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Real OneSidedCurvature LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a L : ℝ} {j : Plane →ₗᵢ[ℝ] E3}
  {u : ℝ → Plane → ℝ} {y : Plane}

private theorem band_later_slope (h : bandCommonList S c e a L j u)
    {t : ℝ} (ht : t ∈ bandAtoms S c e L) (hy : y ∈ ball 0 1) :
    |u t y - u t 0| ≤ 1/12 * ‖y‖ := by
  obtain ⟨hv,_,_,hd⟩ := h.2.2.2.2.2.2.1 t ht
  have H := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hv.1 z hz).differentiableAt (by decide)) hd
    (mem_ball_self zero_lt_one) hy
  rwa [Real.norm_eq_abs,sub_zero] at H

theorem band_later_normal (hs : embedded_surface S) (ha : 0 < a)
    (h : bandCommonList S c e a L j u)
    {r B R : ℝ} (hB : 0 ≤ B) (hy : y ∈ ball 0 (1/4)) (hr : r ∈ bandAtoms S c e L)
    (hgap : ‖D (u r) y - D (u 0) y‖ ≤ B * (|r-0| * ‖c‖/a)) :
    let x := c + a • (j y + u r y • e)
    ‖x-c‖ ≤ a*R →
    ‖y‖ ≤ R ∧ |u r y| ≤ R ∧
    ∃ (w : Plane) (b : ℝ), ‖w‖ ≤ (54+2*B)*R ∧
      3/4 ≤ b ∧ ‖w‖ ^ 2 + b ^ 2 = 1 ∧
      (j w + b • e = gapBaseNormal S x x ∨ j w + b • e = -gapBaseNormal S x x) := by
  intro x hx
  obtain ⟨w,b,hw,hb,hunit,hn⟩ := band_list_normal hs ha h hy hr
  have hy' := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hy
  have hd' := band_later_slope h hr hy'
  obtain ⟨he,hj,_,_,_,hd,hu,_⟩ := h
  have hv : ‖j y + u r y • e‖ ≤ R := by
    unfold x at hx
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le] at hx
    exact (mul_le_mul_iff_right₀ ha).mp hx
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [norm_add_sq_real,j.norm_map,real_inner_smul_right,real_inner_comm e,
    (hj _).mpr ⟨y,rfl⟩,mul_zero,mul_zero,add_zero,norm_smul,he,mul_one,
    Real.norm_eq_abs] at hsq
  have hR := (norm_nonneg _).trans hv
  have h₁ : ‖y‖ ≤ R := by nlinarith only [hsq,hR,sq_nonneg |u r y|]
  have h₂ : |u r y| ≤ R := by nlinarith only [hsq,hR,sq_nonneg ‖y‖]
  refine ⟨h₁,h₂,w,b,hw.trans ?_,hb,hunit,hn⟩
  have hr' : |r-0| * ‖c‖ / a ≤ 2*R := by
    have H := (hu r hr).2.1
    have H' := congrArg abs H
    rw [abs_div,abs_mul,abs_of_nonneg (norm_nonneg c),abs_of_pos ha] at H'
    rw [sub_zero,← H']
    rw [abs_sub_comm] at hd'
    linarith only [abs_sub_abs_le_abs_sub (u r 0) (u r y),hd',h₁,h₂,hR]
  linarith only [norm_le_norm_sub_add (D (u r) y) (D (u 0) y),hd y hy',h₁,
    hgap,mul_le_mul_of_nonneg_left hr' hB]


/-- The nonvertical displacement and the height displacement use the
same small radius, even on a sheet far from the two centers. -/
theorem band_later_hit (h : bandCommonList S c e a L j u)
    {r t R K : ℝ} (hr : r ∈ bandAtoms S c e L)
    (ht : t ∈ bandAtoms S c e L) (hy : y ∈ ball 0 (1/4)) (hy' : ‖y‖ ≤ R)
    (hr' : |u r y| ≤ R) {w : Plane} {b τ : ℝ} (hw : ‖w‖ ≤ K*R)
    (hb : 3/4 ≤ b) (hunit : ‖w‖ ^ 2 + b ^ 2 = 1)
    (hτ : |τ| ≤ 2 * |u t y - u r y|) (hz : y + τ • w ∈ ball 0 1)
    (heq : u r y + τ*b = u t (y + τ • w)) :
    ‖y + τ • w‖ ≤ (1+K)*R ∧ |τ - t*‖c‖/a| ≤ 2*(1+K)*R := by
  have H (s) (hs : s ∈ bandAtoms S c e L) : |u s y| ≤ 1/12 := by
    have H' := band_later_slope h hs (ball_subset_ball (by norm_num) hy)
    have H₀ := (h.2.2.2.2.2.2.1 s hs).2.2.1
    linarith only [abs_sub_abs_le_abs_sub (u s y) (u s 0),H',H₀,mem_ball_zero_iff.mp hy]
  have hτ' : |τ| ≤ 1 := by
    linarith only [abs_sub (u t y) (u r y),hτ,H t ht,H r hr]
  have hb' : |1-b| ≤ ‖w‖ := by
    have hb₁ : b ≤ 1 := by nlinarith only [hunit,sq_nonneg ‖w‖]
    rw [abs_of_nonneg (sub_nonneg.mpr hb₁)]
    nlinarith only [hunit,hb₁,hb,norm_nonneg w]
  have hb'' : |τ*(1-b)| ≤ K*R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ').trans (hb'.trans hw)
  have hyz : ‖y + τ • w‖ ≤ (1+K)*R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul]
    exact add_le_add hy' ((mul_le_of_le_one_left (norm_nonneg _) hτ').trans hw)
  have H' := band_later_slope h ht hz
  rw [← heq,(h.2.2.2.2.2.2.1 t ht).2.1] at H'
  have hR := (norm_nonneg _).trans hy'
  refine ⟨hyz,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [abs_le.mp H',abs_le.mp hb'',abs_le.mp hr',hyz,hR,(norm_nonneg w).trans hw]

end RemovableSingularityLean.Weights
