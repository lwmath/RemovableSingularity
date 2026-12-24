/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakChain
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Ring

/-!
# Quantitative bound for the weak slope chain rule

§2. Each weak second derivative has two terms for each
of the two slope coordinates. Both coefficient fields are
bounded on the disk of integration.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem nh_weak_field_estimate {r M C : ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hM : 0 < M) (g H : Fin 2 → E → ℝ)
    (L W : Fin 2 → E → V) :
    let U := ball (0 : E) r
    let μ := volume.restrict U
    let T := fun x => ∑ j, (g j x • L j x + H j x • W j x)
    (∀ j, MemLp (H j) q μ ∧ MemLp (g j) q μ ∧
      lpNorm (H j) q μ ≤ C ∧ lpNorm (g j) q μ ≤ C) →
    (∀ j, ∀ x ∈ U, ‖L j x‖ ≤ M ∧ ‖W j x‖ ≤ M) →
    MemLp T q μ → lpNorm T q μ ≤ 4 * M * C := by
  intro U μ T hg hL hT
  let J := fun j x => ‖g j x‖ + ‖H j x‖
  have hJ (j) : MemLp (J j) q μ := (hg j).2.1.norm.add (hg j).1.norm
  have hJ' (j) : lpNorm (J j) q μ ≤ C + C := by
    have h := lpNorm_add_le (g := fun x => ‖H j x‖) (hg j).2.1.norm hq
    rw [lpNorm_norm (hg j).2.1.aestronglyMeasurable, lpNorm_norm (hg j).1.aestronglyMeasurable] at h
    exact h.trans (add_le_add (hg j).2.2.2 (hg j).2.2.1)
  have hG := ((hJ 0).add (hJ 1)).const_smul M
  have he : ∀ᵐ x ∂μ, ‖T x‖ ≤ ‖(M • (J 0 + J 1)) x‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_ball] with x hx
    have h (j) : ‖g j x • L j x + H j x • W j x‖ ≤ M * J j x := by
      refine (norm_add_le ..).trans ?_
      rw [norm_smul, norm_smul]
      unfold J
      rw [mul_add, mul_comm M, mul_comm M]
      exact add_le_add (mul_le_mul_of_nonneg_left (hL j x hx).1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hL j x hx).2 (norm_nonneg _))
    simp only [T, Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    refine (norm_add_le ..).trans ((add_le_add (h 0) (h 1)).trans ?_)
    rw [← mul_add, Real.norm_eq_abs]
    exact le_abs_self _
  have hb : lpNorm T q μ ≤ lpNorm (M • (J 0 + J 1)) q μ :=
    ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_mono_ae hT.aestronglyMeasurable he)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM.le] at hb
  have hs := (lpNorm_add_le (g := J 1) (hJ 0) hq).trans (add_le_add (hJ' 0) (hJ' 1))
  exact hb.trans ((mul_le_mul_of_nonneg_left hs hM.le).trans (le_of_eq (by ring)))

end RemovableSingularityLean.LocalGeometry
