/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.LevelLeaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quantitative translation of the disk labels

§3. The zero leaf must pass through the puncture in every
direction. Differentiate its defining equation to estimate the change
of label, including its effect on the mixed spatial derivative.
-/

public section

open Set Metric Filter Topology NormedSpace InnerProductSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus
open RemovalCriteria

local notation "B" => ball (0 : E3) (1 / 4)
local notation "D" => Set.ofPred (fun d : E3 => 1 / 2 < ‖d‖)
local notation "I" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "J" => Ioo (-(1 / 2 : ℝ)) (1 / 2)
local notation "P" => (E3 × E3) × ℝ

local notation "π₂" => ContinuousLinearMap.snd ℝ (E3 × E3) ℝ

variable {W : P → ℝ} {d : E3} {α : E3 → ℝ} {η : ℝ} {q : P}

theorem disk_speed_of_close (h : ‖fderiv ℝ W q - π₂‖ ≤ 1 / 8) :
    fderiv ℝ W q (0,1) ∈ Icc (1 / 2) (5 / 4) := by
  have ha := (fderiv ℝ W q - π₂).le_of_opNorm_le h ((0,1) : P)
  change ‖fderiv ℝ W q (0,1) - 1‖ ≤ _ at ha
  rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one,
    mul_one, Real.norm_eq_abs, abs_le] at ha
  constructor <;> linarith

theorem disk_center_derivative (ha : ContDiffAt ℝ 1 α d)
    (hc : ContDiffAt ℝ 1 W ((0,d),α d))
    (h : ‖fderiv ℝ W ((0,d),α d) - π₂‖ ≤ 1 / 8)
    (hz : ∀ᶠ b in 𝓝 d, W ((0,b),α b) = 0) : ‖fderiv ℝ α d‖ ≤ 1 / 8 := by
  have he := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp d
    (f := fun b => (((0 : E3),b), α b))
    (((hasFDerivAt_const (0 : E3) d).prodMk (hasFDerivAt_id d)).prodMk
      (ha.differentiableAt one_ne_zero).hasFDerivAt)
  have heq : (fun b => W ((0,b),α b)) =ᶠ[𝓝 d] fun _ => 0 := hz
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  erw [he.fderiv, fderiv_const_apply] at hd
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun y hy => ?_
  have hzero : fderiv ℝ W ((0,d),α d) ((0,y),fderiv ℝ α d y) = 0 := DFunLike.congr_fun hd y
  have hle := (fderiv ℝ W ((0,d),α d) - π₂).le_of_opNorm_le h ((0,y),fderiv ℝ α d y)
  change ‖fderiv ℝ W ((0,d),α d) ((0,y),fderiv ℝ α d y) - fderiv ℝ α d y‖ ≤ _ at hle
  rw [hzero, zero_sub, norm_neg, Prod.norm_def, Prod.norm_def, norm_zero, hy,
    max_eq_right zero_le_one] at hle
  rcases le_total ‖fderiv ℝ α d y‖ 1 with hl | hl
  · rwa [max_eq_left hl, mul_one] at hle
  · rw [max_eq_right hl] at hle
    linarith

theorem disk_shift_bounds (ha : ContDiffAt ℝ 1 α q.1.2) (hb : ‖fderiv ℝ α q.1.2‖ ≤ 1 / 8)
    (hc : ContDiffAt ℝ 1 W (q.1,q.2 + α q.1.2))
    (hd : ‖fderiv ℝ W (q.1,q.2 + α q.1.2) - π₂‖ ≤ 1 / 8)
    (hg : ContDiffAt ℝ 1 (diskSpatial W) (q.1,q.2 + α q.1.2))
    (hm : ‖fderiv ℝ (diskSpatial W) (q.1,q.2 + α q.1.2)‖ < η / 2) :
    let V := fun p : P => W (p.1,p.2 + α p.1.2)
    ‖fderiv ℝ V q‖ ≤ 2 ∧ fderiv ℝ V q (0,1) ∈ Icc (1 / 2) (5 / 4) ∧
      ContDiffAt ℝ 1 (diskSpatial V) q ∧ ‖fderiv ℝ (diskSpatial V) q‖ < η := by
  intro V
  let f := fun p : P => (p.1,p.2 + α p.1.2)
  have hf : ContDiffAt ℝ 1 f q := contDiffAt_fst.prodMk
    (contDiffAt_snd.add (ha.comp q (f := fun p : P => p.1.2) contDiffAt_fst.snd))
  have hα := (ha.differentiableAt one_ne_zero).hasFDerivAt.comp q
    (f := fun p : P => p.1.2) hasFDerivAt_fst.snd
  have hdf := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fun_add hα)
  have hnorm : ‖fderiv ℝ f q‖ ≤ 9 / 8 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun y hy => ?_
    have h₁ : ‖y.1‖ ≤ 1 := (norm_fst_le y).trans_eq hy
    have h₂ : ‖y.2‖ ≤ 1 := (norm_snd_le y).trans_eq hy
    have h₃ := (fderiv ℝ α q.1.2).le_of_opNorm_le hb y.1.2
    have h₄ := (norm_snd_le y.1).trans h₁
    erw [hdf.fderiv]
    change ‖(y.1, y.2 + fderiv ℝ α q.1.2 y.1.2)‖ ≤ 9 / 8
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by linarith, (norm_add_le _ _).trans (by linarith)⟩
  have hcomp := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp q (f := f)
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp' := (hg.differentiableAt one_ne_zero).hasFDerivAt.comp q (f := f)
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨?_, ?_, hg.comp q (f := f) hf, ?_⟩
  · have hπ : ‖π₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_of_unit_norm
      zero_le_one fun y hy => (norm_snd_le y).trans_eq hy
    have hW : ‖fderiv ℝ W (f q)‖ ≤ 9 / 8 := by
      have h := norm_add_le (fderiv ℝ W (f q) - π₂) π₂
      rw [sub_add_cancel] at h
      exact h.trans ((add_le_add hd hπ).trans (by norm_num))
    erw [hcomp.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hW hnorm (norm_nonneg _) (by norm_num)).trans (by norm_num))
  · erw [hcomp.fderiv, hdf.fderiv]
    simpa using disk_speed_of_close hd
  · erw [hcomp'.fderiv]
    apply lt_of_le_of_lt (ContinuousLinearMap.opNorm_comp_le _ _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hnorm.trans (by norm_num : (9:ℝ)/8 ≤ 2))
      (norm_nonneg _)) ((lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hm)

end RemovableSingularityLean.FiniteGenus
