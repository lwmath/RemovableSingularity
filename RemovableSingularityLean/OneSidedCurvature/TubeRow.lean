/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the tangent operator from one row and a weighted trace

§4. In a tangent frame starting with the chosen direction,
symmetry controls the off-diagonal entry. Ellipticity in the transverse
direction recovers the remaining diagonal entry from the trace.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace WithLp Matrix
open scoped RealInnerProductSpace

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {n T U : E3} {B : E3 →L[ℝ] E3}

theorem tube_row_frame (hn : ‖n‖ = 1) (ht : ‖T‖ = 1) (ho : ⟪n,T⟫ = 0) :
    ∃ U : E3, ‖U‖ = 1 ∧ ⟪n,U⟫ = 0 ∧ Orthonormal ℝ ![T,U,n] := by
  let U : E3 := toLp 2 (ofLp n ⨯₃ ofLp T)
  have hU : ‖U‖ = 1 := by
    have h : ‖U‖ ^ 2 = ‖n‖ ^ 2 * ‖T‖ ^ 2 - ⟪T,n⟫ ^ 2 := by
      simp_rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, U, cross_dot_cross, dotProduct_comm (ofLp T) (ofLp n), sq]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [h,hn,ht,real_inner_comm,ho]
    norm_num
  have hnU : ⟪U,n⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    exact dot_self_cross _ _
  have htU : ⟪U,T⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    exact dot_cross_self _ _
  have hu : ⟪n,U⟫ = 0 := (real_inner_comm _ _).trans hnU
  have hv : ⟪T,U⟫ = 0 := (real_inner_comm _ _).trans htU
  have hw : ⟪T,n⟫ = 0 := (real_inner_comm _ _).trans ho
  refine ⟨U,hU,hu,orthonormal_iff_ite.mpr fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [hn,ht,hU,ho,hnU,htU,hu,hv,hw]

private theorem tube_row_expand (hb : Orthonormal ℝ ![T,U,n]) (v : E3) :
    ⟪T,v⟫ • T + ⟪U,v⟫ • U + ⟪n,v⟫ • n = v := by
  let b := OrthonormalBasis.mk hb
    (hb.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have h := b.sum_repr v
  simp only [OrthonormalBasis.repr_apply_apply,Fin.sum_univ_three,b,OrthonormalBasis.coe_mk] at h
  exact h

private theorem tube_row_trace (hb : Orthonormal ℝ ![T,U,n]) (hB : B n = 0)
    (P : E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    (∑ i, P (B (b₃ i)) (b₃ i)) = P (B T) T + P (B U) U := by
  let b := OrthonormalBasis.mk hb
    (hb.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let L := ((toDual ℝ E3).symm.toContinuousLinearMap.comp (P.comp B)).toLinearMap
  have hL (v : E3) : ⟪v,L v⟫ = P (B v) v := by
    rw [real_inner_comm]
    exact toDual_symm_apply
  have h := (L.trace_eq_sum_inner b₃).symm.trans (L.trace_eq_sum_inner b)
  simp only [hL,b,OrthonormalBasis.coe_mk] at h
  rw [h,Fin.sum_univ_three]
  change P (B T) T + P (B U) U + P (B n) n = _
  rw [hB,map_zero,zero_apply,add_zero]

private theorem tube_row_norm (hb : Orthonormal ℝ ![T,U,n]) (hB : B n = 0)
    (ht : ‖T‖ = 1) (hu : ‖U‖ = 1) : ‖B‖ ≤ ‖B T‖ + ‖B U‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h := congrArg B (tube_row_expand hb v)
  rw [map_add,map_add,map_smul,map_smul,map_smul,hB,smul_zero,add_zero] at h
  rw [← h,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,mul_comm ‖B T‖]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm T v).trans_eq
      (by rw [ht,one_mul])) (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,mul_comm ‖B U‖]
  exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm U v).trans_eq
    (by rw [hu,one_mul])) (norm_nonneg _)

theorem tube_row {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} {B : E3 →L[ℝ] E3} {n T : E3},
      ‖n‖ = 1 → ‖T‖ = 1 → ⟪n,T⟫ = 0 → B n = 0 → (∀ v w, ⟪B v,w⟫ = ⟪v,B w⟫) →
      ‖P‖ ≤ M → (∀ v, ⟪n,v⟫ = 0 → l * ‖v‖ ^ 2 ≤ P v v) →
      ‖B‖ ≤ C * (‖B T‖ + |∑ i, P (B (b₃ i)) (b₃ i)|) := by
  refine ⟨(2 * l + 1 + 2 * M) / l,by positivity,?_⟩
  intro P B n T hn ht ho hB hs hP he
  obtain ⟨U,hu,hnu,hb⟩ := tube_row_frame hn ht ho
  let a := ⟪T,B U⟫
  let d := ⟪U,B U⟫
  let r := ∑ i, P (B (b₃ i)) (b₃ i)
  have ha : |a| ≤ ‖B T‖ := by
    unfold a
    rw [← hs]
    simpa only [hu,mul_one] using abs_real_inner_le_norm (B T) U
  have hbu : B U = a • T + d • U := by
    have h := tube_row_expand hb (B U)
    rw [← hs n U,hB,inner_zero_left,zero_smul,add_zero] at h
    exact h.symm
  have hnU : ‖B U‖ ≤ ‖B T‖ + |d| := by
    rw [hbu]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,ht,hu,mul_one,mul_one]
    exact add_le_add_left ha _
  have hr : d * P U U = r - P (B T) T - a * P T U := by
    unfold r
    rw [tube_row_trace hb hB P,hbu,map_add,map_smul,map_smul,
      add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have hp (v w : E3) (hw : ‖w‖ = 1) : |P v w| ≤ M * ‖v‖ := by
    simpa only [Real.norm_eq_abs,hw,mul_one] using
      (P v).le_of_opNorm_le (P.le_of_opNorm_le hP v) w
  have hpu : l ≤ P U U := by simpa only [hu,one_pow,mul_one] using he U hnu
  have hd : |d| * l ≤ |r| + 2 * M * ‖B T‖ := by
    refine (mul_le_mul_of_nonneg_left hpu (abs_nonneg d)).trans ?_
    rw [← abs_of_pos (hl.trans_le hpu),← abs_mul,hr]
    have hm : |P T U| ≤ M := by simpa only [ht,mul_one] using hp T U hu
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h := add_le_add ((abs_sub r _).trans
      (add_le_add le_rfl (hp (B T) T ht))) (mul_le_mul ha hm (abs_nonneg _) (norm_nonneg _))
    exact h.trans_eq (by ring)
  have hbound := (tube_row_norm hb hB ht hu).trans (add_le_add le_rfl hnU)
  change ‖B‖ ≤ (2 * l + 1 + 2 * M) / l * (‖B T‖ + |r|)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right hbound hl.le,hd,norm_nonneg (B T),
    mul_nonneg (add_nonneg hl.le hM) (abs_nonneg r)]

end RemovableSingularityLean.OneSidedCurvature
