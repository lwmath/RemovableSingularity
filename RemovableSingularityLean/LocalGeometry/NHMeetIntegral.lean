/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMeetBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# The normal height and the vertical difference

§2. Integrate along the entire horizontal displacement.
No division by the height is needed at a coincidence.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "U" => ball (0 : Plane) 1
local notation "D" => fderiv ℝ
local notation "Nh" => graphNormalHorizontal
local notation "Nv" => graphNormalVertical

variable {u v : Plane → ℝ} {x : Plane} {s t : ℝ}

theorem nh_meet_integral (hx : x ∈ U) (hdu : ‖D u x‖ ≤ 1 / 4)
    (hv : ∀ y ∈ U, ContDiffAt ℝ 2 v y) (hdv : ∀ y ∈ U, ‖D v y‖ ≤ 1 / 4)
    (hy : x + s • Nh (D u x) ∈ U)
    (he : u x + s * Nv (D u x) = v (x + s • Nh (D u x))) :
    let N := Nh (D u x)
    let b := Nv (D u x) - ∫ τ in (0 : ℝ)..1, D v (x + (τ * s) • N) N
    1 / 2 ≤ b ∧ b ≤ 2 ∧ s * b = v x - u x := by
  intro N b
  let c := fun τ : ℝ => x + (τ * s) • N
  let g := fun τ : ℝ => D v (c τ) N
  have hc : Continuous c :=
    continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hc' (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : c τ ∈ U := by
    have h := (convex_ball _ _).add_smul_mem hx hy hτ
    rwa [show c τ = x + τ • s • N by rw [smul_smul]]
  have hg : ContinuousOn g (Icc 0 1) := by
    intro τ hτ
    have h : ContinuousAt (D v) (c τ) :=
      (hv _ (hc' τ hτ)).continuousAt_fderiv (by decide)
    exact ((h.comp (f := c) hc.continuousAt).clm_apply continuousAt_const).continuousWithinAt
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun k => v (c k)) (s * g τ) τ := by
    rw [uIcc_of_le zero_le_one]
    intro τ hτ
    have hd' : HasDerivAt c (s • N) τ := by
      simpa only [one_mul, c] using
        (((hasDerivAt_id' τ).mul_const s).smul_const N).const_add x
    have h := ((hv _ (hc' τ hτ)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt τ hd'
    rw [map_smul, smul_eq_mul] at h
    exact h
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_const.mul hg).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul, show c 1 = x + s • N by simp [c],
    show c 0 = x by simp [c], ← he] at hI
  have hb : ∀ τ ∈ uIoc (0 : ℝ) 1, ‖g τ‖ ≤ 1 / 4 := by
    rw [uIoc_of_le zero_le_one]
    intro τ hτ
    exact ((D v (c τ)).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (nh_normal_bounds _).1).trans (hdv _ (hc' τ (Ioc_subset_Icc_self hτ))))
  have hJ : |∫ τ in (0 : ℝ)..1, g τ| ≤ 1 / 4 := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  change 1 / 2 ≤ Nv (D u x) - (∫ τ in (0 : ℝ)..1, g τ) ∧
    Nv (D u x) - (∫ τ in (0 : ℝ)..1, g τ) ≤ 2 ∧
    s * (Nv (D u x) - (∫ τ in (0 : ℝ)..1, g τ)) = v x - u x
  refine ⟨?_, ?_, ?_⟩
  · linarith only [abs_le.mp hJ, nh_vertical_lower hdu]
  · linarith only [abs_le.mp hJ, abs_le.mp (nh_normal_bounds (D u x)).2]
  · rw [mul_sub, hI]
    linarith

end RemovableSingularityLean.LocalGeometry
