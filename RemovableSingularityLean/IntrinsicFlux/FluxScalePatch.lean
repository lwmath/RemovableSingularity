/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxGeodesicEstimate
public import RemovableSingularityLean.LocalGeometry.ChartScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stationary integrand on a rescaled patch

§5. The half ball lands in the original
compact set of positions. The unit ball stays in the original open
chart, including for the frozen integrand at scale zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1
local notation "T" => (Set.prod K (sphere (0 : E3) 1))

theorem flux_scale_patch {c : E3} {r : ℝ} (h : ‖c‖ + |r| / 2 ≤ 1 / 2) :
    |r| ≤ 1 ∧ MapsTo (fun y : E3 => c + r • y) K K ∧
      MapsTo (fun y : E3 => c + r • y) U U := by
  have hr : |r| ≤ 1 := by linarith only [h,norm_nonneg c]
  have hnorm (y : E3) : ‖c + r • y‖ ≤ ‖c‖ + |r| * ‖y‖ := by
    simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le c (r • y)
  refine ⟨hr,?_,?_⟩
  · intro y hy
    refine mem_closedBall_zero_iff.mpr ((hnorm y).trans ?_)
    have hm := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (abs_nonneg r)
    linarith only [hm,h]
  · intro y hy
    refine mem_ball_zero_iff.mpr ((hnorm y).trans_lt ?_)
    rcases (abs_nonneg r).eq_or_lt with he|hp
    · rw [← he,zero_mul,add_zero]
      linarith only [h,he]
    have hm := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hp
    linarith only [h,hr,hm]

theorem flux_scale_inputs {F : E3 → E3 → ℝ} {l : ℝ}
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {c : E3} {r : ℝ} (h : ‖c‖ + |r| / 2 ≤ 1 / 2) :
    let G := fun y : E3 => F (c + r • y)
    (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ G y n) ∧
    (∀ y ∈ U, ∀ (z : E3) (t : ℝ), G y (t • z) = |t| * G y z) ∧
    (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z)) ∧
    (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) n w w) := by
  intro G
  have hu := (flux_scale_patch h).2.2
  refine ⟨fun y hy => hb _ (hu hy),fun y hy => hh _ (hu hy),?_,fun y hy => hell _ (hu hy)⟩
  intro y hy z hz
  exact contDiffAt_chartScale (F := Function.uncurry F) (x₀ := c) (t := r) (p := (y,z))
    (hf _ (hu hy) _ hz)


end RemovableSingularityLean.IntrinsicFlux
