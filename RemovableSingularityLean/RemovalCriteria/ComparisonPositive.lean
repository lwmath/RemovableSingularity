/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
import RemovableSingularityLean.RemovalCriteria.WhiteLower
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ellipticity of the comparison disk equation

The small scale places the graph inside the unit ball. The graph area
vector has normal component one, so the horizontal Hessian estimate
applies throughout the closed parameter disk.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Metric
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Symmetry and a uniform lower bound for the variable principal coefficients. -/
theorem comparison_positive {F : E3 → E3 → ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {l h : ℝ} {y p : Plane} {u : ℝ}
    (hn : ‖n‖ = 1) (ho : ∀ y, ⟪n, i y⟫ = 0)
    (hy : ‖y‖ ≤ 1) (hp : ‖p‖ ≤ 1) (hu : |u| ≤ 2) (hs : |h| ≤ 1 / 8) (hl : 0 < l)
    (hh : ∀ y ∈ ball (0 : E3) 1, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ ball (0 : E3) 1, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w) :
    let A := comparisonA F h n i.toContinuousLinearMap y u p
    (∀ j k, A j k = A k j) ∧
      ∀ w : Plane, l / 48 * ‖w‖ ^ 2 ≤ ∑ j, ∑ k, A j k * w j * w k := by
  intro A
  let x := h • (i y + u • n)
  let N := n - i p
  have hx : x ∈ ball (0 : E3) 1 := by
    have hg : ‖i y + u • n‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [i.norm_map, norm_smul, Real.norm_eq_abs, hn, mul_one]
      exact (add_le_add hy hu).trans (by norm_num)
    unfold x
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hs hg (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)
  have hc (z : E3) (hz : z ≠ 0) : ContDiffAt ℝ 2 (F x) z :=
    ((hF x hx z hz).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
      (f := fun b => (x, b)) z (contDiffAt_const.prodMk contDiffAt_id)
  have hd : ⟪n, N⟫ = 1 := by
    unfold N
    rw [inner_sub_right, ho, sub_zero, real_inner_self_eq_norm_sq, hn, one_pow]
  constructor
  · have hN : N ≠ 0 := by
      intro hz
      rw [hz, inner_zero_right] at hd
      exact zero_ne_one hd
    exact fun j k => (hc N hN).isSymmSndFDerivAt (by norm_num) (i (e₂ j)) (i (e₂ k))
  · intro w
    have hN : ‖N‖ ≤ 3 := by
      refine (norm_sub_le n (i p)).trans ?_
      rw [hn, i.norm_map]
      exact (add_le_add le_rfl hp).trans (by norm_num)
    have h := white_graph_elliptic hl (hh x hx) hc (hell x hx) hn hN hd (ho w)
    rw [i.norm_map] at h
    refine h.trans_eq ?_
    let P := fderiv ℝ (fderiv ℝ (F x)) N
    change P (i w) (i w) = ∑ j, ∑ k, P (i (e₂ j)) (i (e₂ k)) * w j * w k
    conv => lhs; rw [← (e₂).sum_repr w, map_sum, map_sum P, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_smul, smul_apply, smul_eq_mul, EuclideanSpace.basisFun_repr]
    ring

end RemovableSingularityLean.RemovalCriteria
