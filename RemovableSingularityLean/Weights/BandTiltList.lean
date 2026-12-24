/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTiltPair
public import RemovableSingularityLean.Weights.BandTiltLog
public import RemovableSingularityLean.Weights.BandTiltHit
public import RemovableSingularityLean.Weights.BandCommonGap
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corresponding tilted hits for all labels

§6. Use the same parameter interval and the same small
slope for the entire list. Each hit lies in the surface, and the label
of the base point has parameter zero.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Set OneSidedCurvature LocalGeometry RemovalCriteria Filter
open scoped RealInnerProductSpace Topology ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a : ℝ} {i j : Plane →ₗᵢ[ℝ] E3}

variable {T C : ℝ} {u : ℝ → Plane → ℝ} {y w : Plane}

private theorem band_list_vertical (h : bandCommonList S c e a T j u)
    (hy : y ∈ ball 0 (1/4)) {t : ℝ} (ht : t ∈ bandAtoms S c e T) :
    |u t y| ≤ 1/12 := by
  obtain ⟨_,_,_,_,_,_,hu,_⟩ := h
  obtain ⟨hv,_,hv0,hd⟩ := hu t ht
  have H := (convex_ball (0:Plane) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hv.1 z hz).differentiableAt (by decide)) hd (mem_ball_self zero_lt_one)
    (ball_subset_ball (by norm_num) hy)
  rw [Real.norm_eq_abs,sub_zero] at H
  linarith only [abs_sub_abs_le_abs_sub (u t y) (u t 0),H,hv0,mem_ball_zero_iff.mp hy]

theorem band_list_hits {b : ℝ} {r : ℝ}
    (h : bandCommonList S c e a T j u)
    (hy : y ∈ ball 0 (1/4)) (hw : ‖w‖ ≤ 1) (hb : 3/4 ≤ b)
    (hr : r ∈ bandAtoms S c e T) :
    let x := c + a • (j y + u r y • e)
    let n := j w + b • e
    ∃ τ : ℝ → ℝ, τ r = 0 ∧ ∀ t ∈ bandAtoms S c e T,
      |τ t| ≤ 2 * |u t y - u r y| ∧ y + τ t • w ∈ ball 0 1 ∧
      u r y + τ t*b = u t (y + τ t • w) ∧ x + (a * τ t) • n ∈ S ∧
      ∀ s : ℝ, y + s • w ∈ ball 0 1 → u r y + s*b = u t (y + s • w) → s = τ t := by
  classical
  intro x n
  have H (t) (ht : t ∈ bandAtoms S c e T) := band_list_vertical h hy ht
  obtain ⟨_,_,_,_,_,_,hu,_⟩ := h
  have hhit (t) (ht : t ∈ bandAtoms S c e T) := band_tilt_hit
    (hu t ht).1.1 (hu t ht).2.2.2 hy hw hb (q := u r y) (by
      linarith only [abs_sub (u t y) (u r y),H t ht,H r hr])
  choose! τ hτ hy' heq huniq using hhit
  refine ⟨τ,?_,?_⟩
  · have H' := hτ r hr
    rw [sub_self,abs_zero,mul_zero] at H'
    exact abs_eq_zero.mp (le_antisymm H' (abs_nonneg _))
  intro t ht
  refine ⟨hτ t ht,hy' t ht,heq t ht,?_,huniq t ht⟩
  have hm := ((hu t ht).1.2.2 _ (hy' t ht)).1
  change c + a • (j (y + τ t • w) + u t (y + τ t • w) • e) ∈ S at hm
  rw [← heq t ht,map_add,map_smul,add_smul,mul_smul] at hm
  rw [add_add_add_comm,← smul_add,smul_add a,← mul_smul,← add_assoc] at hm
  exact hm

theorem band_list_separation (h : bandCommonList S c e a T j u)
    (hy : y ∈ ball 0 (1/4)) (ha : 0 < a) (hC : 0 ≤ C)
    (hd : ∀ z ∈ ball (0:Plane) (1/2), ∀ s ∈ bandAtoms S c e T, ∀ t ∈ bandAtoms S c e T,
        ‖D (u t) z - D (u s) z‖ ≤ C * (|t-s| * ‖c‖/a))
    {s t : ℝ} (hs : s ∈ bandAtoms S c e T) (ht : t ∈ bandAtoms S c e T) :
    |u t y - u s y| ≤ (1+C) * (|t-s| * ‖c‖/a) := by
  obtain ⟨_,_,_,_,_,_,hu,_⟩ := h
  have hD (r) (hr : r ∈ bandAtoms S c e T) (z) (hz : z ∈ ball (0:Plane) (1/2)) :=
    ((hu r hr).1.1 z (ball_subset_ball (by norm_num) hz)).differentiableAt (by decide)
  have H := (convex_ball (0:Plane) (1/2)).norm_image_sub_le_of_norm_fderiv_le
    (f := u t - u s) (fun z hz => (hD t ht z hz).sub (hD s hs z hz))
    (fun z hz => show ‖D (u t-u s) z‖ ≤ C * (|t-s| * ‖c‖/a) by
      rw [fderiv_sub (hD t ht z hz) (hD s hs z hz)]
      exact hd z hz s hs t ht)
    (mem_ball_self (by norm_num)) (ball_subset_ball (by norm_num) hy)
  rw [Real.norm_eq_abs,sub_zero,Pi.sub_apply,Pi.sub_apply] at H
  have he : |u t 0 - u s 0| = |t-s| * ‖c‖/a := by
    rw [(hu t ht).2.1,(hu s hs).2.1,← sub_div,← sub_mul,abs_div,abs_of_pos ha,abs_mul,abs_norm]
  have h₀ := abs_sub_abs_le_abs_sub (u t y - u s y) (u t 0 - u s 0)
  rw [he] at h₀
  have hm := mul_le_of_le_one_right (by positivity : 0 ≤ C * (|t-s| * ‖c‖/a))
    ((mem_ball_zero_iff.mp hy).le.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  linarith only [h₀,H,hm]

open NormedSpace InnerProductSpace

theorem band_list_normal {r : ℝ} (hs : embedded_surface S) (ha : 0 < a)
    (h : bandCommonList S c e a T j u)
    (hy : y ∈ ball 0 (1/4)) (hr : r ∈ bandAtoms S c e T) :
    let x := c + a • (j y + u r y • e)
    ∃ (w : Plane) (b : ℝ),
      ‖w‖ ≤ ‖D (u r) y‖ ∧ 3/4 ≤ b ∧ ‖w‖ ^ 2 + b ^ 2 = 1 ∧
      (j w + b • e = gapBaseNormal S x x ∨ j w + b • e = -gapBaseNormal S x x) := by
  intro x
  obtain ⟨he,hj,_,_,_,_,hu,_⟩ := h
  have hy' := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hy
  let g := gradient (u r) y
  let N := e - j g
  let b := ‖N‖⁻¹
  let w := b • (-g)
  have hg : ‖g‖ = ‖D (u r) y‖ := by unfold g;rw [gradient,LinearIsometryEquiv.norm_map]
  obtain ⟨hl,_,hdir⟩ := tube_normal_direction hs ha he hj (hu r hr).1 hy'
  have hn : 1 ≤ ‖N‖ := hl
  have hn' := zero_lt_one.trans_le hn
  have hb : 0 < b := inv_pos.mpr hn'
  have hN : ‖N‖ ≤ 4/3 := by
    refine (norm_sub_le e (j g)).trans ?_
    rw [he,j.norm_map,hg]
    linarith only [(hu r hr).2.2.2 y hy']
  have heq : j w + b • e = normalize N := by
    unfold w b N
    rw [map_smul,map_neg,← smul_add,add_comm,← sub_eq_add_neg]
    rfl
  refine ⟨w,b,?_,?_,?_,?_⟩
  · rw [show w = b • (-g) from rfl,norm_smul,norm_neg,hg,Real.norm_of_nonneg hb.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)
  · unfold b
    rw [← one_div,le_div_iff₀ hn']
    linarith only [hN]
  · have H : ‖j w + b • e‖ ^ 2 = 1 := by rw [heq,norm_normalize (norm_pos_iff.mp hn'),one_pow]
    rw [norm_add_sq_real,j.norm_map,real_inner_smul_right,real_inner_comm e,
      (hj _).mpr ⟨w,rfl⟩,mul_zero,mul_zero,add_zero,norm_smul b e,he,mul_one,
      Real.norm_of_nonneg hb.le] at H
    exact H
  rw [heq]
  exact hdir

end RemovableSingularityLean.Weights
