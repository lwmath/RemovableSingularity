/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthDirection
public import RemovableSingularityLean.RemovalCriteria.GrowthPosition
public import RemovableSingularityLean.RemovalCriteria.GrowthPositionBounds
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The pointwise Hardy test

§3. Test the first variation with the position vector
times the squared cutoff. Use tangency before applying Young's inequality.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

theorem growth_hard_point {F : E3 → E3 → ℝ} {S : Set E3} {x n : E3} {l L : ℝ} {v : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hn : euclideanUnitNormal S x n)
    (hl : 0 < l) (hL : 0 < L) (hr : ‖x‖ ≤ l / L)
    (hb : l ≤ F x n ∧ F x n ≤ L) (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hd : DifferentiableAt ℝ (F x) n) (h₁ : ‖fderiv ℝ (fun y => F y n) x‖ ≤ L)
    (h₂ : ‖fderiv ℝ (F x) n‖ ≤ L) (hv : DifferentiableAt ℝ v x) :
    l ^ 2 * v x ^ 2 ≤
      2 * l * firstVariationDensity F ((fun y => v y ^ 2) • (id : E3 → E3)) x n +
      16 * L ^ 2 * (‖x‖ ^ 2 * ‖gapBaseGradient S v x‖ ^ 2) := by
  let W := F x n • x - ⟪n,x⟫ • gradient (F x) n
  obtain ⟨ht,hW,hb'⟩ := growth_position_bounds hl hL hr hn.1 hb hh hd h₁ h₂
  have hw : |fderiv ℝ v x W| ≤ ‖gapBaseGradient S v x‖ * (2 * L * ‖x‖) := by
    rw [growth_direction hs hx hn ht hv]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
  have he : -(v x * fderiv ℝ v x W) ≤ |v x| * (‖gapBaseGradient S v x‖ * (2 * L * ‖x‖)) :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  have hsq := sq_nonneg (l * |v x| - 4 * L * ‖x‖ * ‖gapBaseGradient S v x‖)
  rw [sub_sq,mul_pow,sq_abs] at hsq
  rw [growth_position (φ := fun y => v y ^ 2) hh hd (hv.pow 2),(hv.hasFDerivAt.pow 2).fderiv]
  simp only [smul_apply,smul_eq_mul,show 2 - 1 = (1:ℕ) from rfl,pow_one,two_smul]
  unfold W at he
  linarith only [hsq,mul_le_mul_of_nonneg_left he hl.le,
    mul_le_mul_of_nonneg_left hb' (show 0 ≤ l * v x ^ 2 by positivity)]

end RemovableSingularityLean.RemovalCriteria
