/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Changing the frame and commuting derivative slots

§2. Resolve an ambient mixed trace in a moving orthonormal
frame and commute the slots of the third Fréchet derivative before
restricting the normal Hessian to the tangent plane.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Joint" => (E3 × E3) →L[ℝ] (E3 × E3) →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- Decompose the mixed trace into its tangent and normal contributions. -/
theorem jo_frame_trace {n : E3} {e : Fin 2 → E3}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0) (H : Joint) :
    (∑ k, H (b₃ k, 0) (0, b₃ k)) = (∑ k, H (e k, 0) (0, e k)) + H (n, 0) (0, n) := by
  have hen (k) : ⟪e k, n⟫ = 0 := (real_inner_comm n _).trans (ht k)
  let a : Fin 3 → E3 := ![e 0, e 1, n]
  have ha : Orthonormal ℝ a := by
    refine orthonormal_iff_ite.mpr fun k l => ?_
    fin_cases k <;> fin_cases l <;>
      simp [a, orthonormal_iff_ite.mp he, ht, hen, hn, he.1]
  let b := OrthonormalBasis.mk ha
    (ha.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let B := ((compL ℝ E3 (E3 × E3) ℝ).flip (inr ℝ E3 E3)).comp (H.comp (inl ℝ E3 E3))
  let T := ((toDual ℝ E3).symm.toContinuousLinearMap.comp B).toLinearMap
  have hB (v : E3) : ⟪v, T v⟫ = H (v, 0) (0, v) := by
    rw [real_inner_comm]
    exact toDual_symm_apply
  have h := (T.trace_eq_sum_inner b₃).symm.trans (T.trace_eq_sum_inner b)
  simp only [hB, b, OrthonormalBasis.coe_mk] at h
  rw [h, Fin.sum_univ_three, Fin.sum_univ_two]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {z : V}

private theorem third_flip_right (hg : ContDiffAt ℝ 3 G z) (u v w : V) :
    D (D (D G)) z u v w = D (D (D G)) z u w v := by
  have h := ((hg.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1)
    (by decide)).differentiableAt one_ne_zero
  have hpair (p q : V) := (h.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) p z)).clm_apply (hasFDerivAt_const (𝕜 := ℝ) q z)
  have heq : (fun y => D (D G) y v w) =ᶠ[𝓝 z] fun y => D (D G) y w v := by
    filter_upwards [hg.eventually (by simp)] with y hy
    exact hy.isSymmSndFDerivAt (by norm_num) v w
  have ha := ((hpair v w).fderiv.symm.trans (heq.fderiv_eq (𝕜 := ℝ))).trans
    (hpair w v).fderiv
  simpa using DFunLike.congr_fun ha u

/-- Move a differentiated normal slot to the front of a third derivative. -/
theorem jo_third_cycle (hg : ContDiffAt ℝ 3 G z) (u v w : V) :
    D (D (D G)) z u v w = D (D (D G)) z w u v := by
  rw [third_flip_right hg u v w,
    (hg.fderiv_right (m := 2) (by decide)).isSymmSndFDerivAt (by norm_num) u w]

/-- Exchange the two outer slots of a third derivative. -/
theorem jo_third_reverse (hg : ContDiffAt ℝ 3 G z) (u v w : V) :
    D (D (D G)) z u v w = D (D (D G)) z w v u :=
  (jo_third_cycle hg u v w).trans (third_flip_right hg w u v)

end RemovableSingularityLean.LocalGeometry
