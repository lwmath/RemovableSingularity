/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentUniform
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp

/-!
# The tangent graph in units of the original ball radius

§2. On a fixed disk depending only on the curvature ceiling
the rescaled height has bounded first and second derivatives. These
are the geometric estimates used by the exponential argument. The
higher order estimates in graphbound require separate PDE inputs.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

variable {i : Plane →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] Plane} {m : Space}

variable {F : Plane → Space} {a : Plane}

variable {u : Plane → ℝ}

/-- Height in units of the length L. -/
@[expose] noncomputable def tangentUnitHeight (u : Plane → ℝ) (L : ℝ) (a : Plane) : ℝ :=
  L⁻¹ * u (L • a)

theorem fderiv_tangentUnitHeight (hl : 0 < L) (hu : DifferentiableAt ℝ u (L • a)) :
    fderiv ℝ (tangentUnitHeight u L) a = fderiv ℝ u (L • a) := by
  let D := L • ContinuousLinearMap.id ℝ Plane
  have hd := (hu.hasFDerivAt.comp a (D.hasFDerivAt (x := a))).const_smul L⁻¹
  ext v
  rw [show fderiv ℝ (tangentUnitHeight u L) a = _ from hd.fderiv]
  simp [D, hl.ne']

theorem fderiv_fderiv_tangentUnitHeight (hl : 0 < L) (hu : ContDiffAt ℝ 2 u (L • a)) :
    fderiv ℝ (fderiv ℝ (tangentUnitHeight u L)) a = L • fderiv ℝ (fderiv ℝ u) (L • a) := by
  let D := L • ContinuousLinearMap.id ℝ Plane
  have he : fderiv ℝ (tangentUnitHeight u L) =ᶠ[𝓝 a] fderiv ℝ u ∘ D := by
    filter_upwards [D.continuous.continuousAt.eventually (hu.eventually (by simp))] with z hz
    exact fderiv_tangentUnitHeight hl (hz.differentiableAt (by decide))
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [he.fderiv_eq, (hd.hasFDerivAt.comp (f := D) a (D.hasFDerivAt (x := a))).fderiv]
  ext v w
  simp [D]

/-- On the fixed disk the bounds are independent of L. -/
theorem IsTangentGraphDisk.unit_height (hc : 0 ≤ C) (hl : 0 < L)
    (h : IsTangentGraphDisk S x i n u (tangentFraction C * L) (8 * (C / L))) :
    let w := tangentUnitHeight u L
    let B := ball (0 : Plane) (tangentFraction C)
    w 0 = 0 ∧ fderiv ℝ w 0 = 0 ∧ ContDiffOn ℝ 2 w B ∧
      ∀ a ∈ B, tangentGraph x i n u (L • a) = x + L • tangentGraph 0 i n w a ∧
        ‖fderiv ℝ w a‖ ≤ 4 / 3 ∧ ‖fderiv ℝ (fderiv ℝ w) a‖ ≤ 8 * C := by
  obtain ⟨_, _, h0, hd, hu, hg, hh, _⟩ := h
  have hm : MapsTo (fun a : Plane => L • a) (ball 0 (tangentFraction C))
      (ball 0 (tangentFraction C * L)) := by
    intro a ha
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_comm L]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp ha) hl
  have hu' (a : Plane) (ha : a ∈ ball 0 (tangentFraction C)) :=
    hu.contDiffAt (isOpen_ball.mem_nhds (hm ha))
  have hz := hu' 0 (mem_ball_self (tangentFraction_pos hc))
  refine ⟨by simp [tangentUnitHeight, h0], ?_,
    contDiffOn_const.mul (hu.comp ((L • ContinuousLinearMap.id ℝ Plane).contDiff.contDiffOn) hm), ?_⟩
  · rw [fderiv_tangentUnitHeight hl (hz.differentiableAt (by decide)), smul_zero, hd]
  intro a ha
  have ha' := hu' a ha
  refine ⟨?_, ?_, ?_⟩
  · simp [tangentGraph, tangentUnitHeight, map_smul, smul_add, smul_smul, hl.ne']
  · rw [fderiv_tangentUnitHeight hl (ha'.differentiableAt (by decide))]
    exact hg _ (hm ha)
  · rw [fderiv_fderiv_tangentUnitHeight hl ha']
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    let D := fderiv ℝ (fderiv ℝ u) (L • a)
    have hD : ‖D‖ ≤ 8 * (C / L) := hh _ (hm ha)
    have hb := ((D v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v))) (norm_nonneg w))
    change ‖L • D v w‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    exact (mul_le_mul_of_nonneg_left hb hl.le).trans_eq (by field_simp)

end RemovableSingularityLean.LocalGeometry
