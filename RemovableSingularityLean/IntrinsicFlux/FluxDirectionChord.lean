/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Near equality for a chord joining two minimizing rays

§5. Extend the first ray forwards and follow the
second ray backwards for the same length. Near equality in the
triangle inequality forces the two radial velocities to be close.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

private theorem flux_joint_chord {u : ℝ} (hu : 0 < u) (x y p q v w : E3) :
    dist p q ≤ ‖p-x-u • v‖ + dist x y + ‖y-q-u • w‖ + u * ‖v+w‖ := by
  rw [dist_eq_norm,dist_eq_norm,← Real.norm_of_nonneg hu.le,← norm_smul,Real.norm_of_nonneg hu.le]
  have he : p - q = (p-x-u • v + (x-y) + (y-q-u • w)) + u • (v+w) := by module
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)

theorem flux_direction_chord {x y p q v w : E3} {u b t δ : ℝ} (hu : 0 < u)
    (hδ : 0 < δ) (hb : 184*b < δ^2) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hxy : dist x y ≤ b*u)
    (hp : ‖p-x-u • v‖ ≤ 4*b*u) (hq : ‖y-q-u • w‖ ≤ 4*b*u)
    (ht : 2*u - b*u ≤ t) (hd : t ≤ dist p q + 36*b*u) :
    ‖v-w‖ < δ := by
  have hh : 2 - ‖v+w‖ ≤ 46*b := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [flux_joint_chord hu x y p q v w,hxy,hp,hq,ht,hd]
  have hn : ‖v+w‖ ≤ 2 := (norm_add_le v w).trans (by rw [hv,hw]; norm_num)
  have he : ‖v-w‖^2 = (2-‖v+w‖)*(2+‖v+w‖) := by
    rw [mul_comm,← sq_sub_sq,norm_sub_sq_real,norm_add_sq_real,hv,hw]
    ring
  have hs : ‖v-w‖^2 < δ^2 := by
    rw [he]
    exact lt_of_le_of_lt (by nlinarith only [hh,hn,sq_nonneg (2-‖v+w‖)]) hb
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hs

end RemovableSingularityLean.IntrinsicFlux
