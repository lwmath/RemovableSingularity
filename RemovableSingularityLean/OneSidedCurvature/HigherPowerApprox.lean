/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
public import RemovableSingularityLean.OneSidedCurvature.HigherMoll
import RemovableSingularityLean.OneSidedCurvature.HigherChain
import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Tactic.NormNum

/-!
# Smooth ambient approximations to a real power of the curvature weight

On a disk strictly between the two chart radii the power has weak L⁴
partials. Smooth it on the smaller disk and extend the smooth speeds
to the ambient space by the fixed affine projection.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature.HigherFluxChart

open Metric MeasureTheory Set Filter Topology LocalGeometry
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {F : E3 → E3 → ℝ} {S : Set E3}

/-- On the full smaller chart a common sequence of smooth ambient speeds
converges uniformly to the given power. Its two planar partials converge
strongly in L² to the corresponding multiples of the logarithmic form. -/
theorem power_approx (A : HigherFluxChart F S) (α : ℝ) :
    let V := higherSurfaceV F S
    let Z := fun y => higherLog (A.T y 0 0) (A.T y 0 1) (higherV (A.T y))
      (fun k => A.dT y k 0 0) (fun k => A.dT y k 0 1)
    ∃ u : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ n, ContDiff ℝ ∞ (fun z => u n (A.Q (z - A.x)))) ∧
      TendstoUniformlyOn (fun n z => u n (A.Q (z - A.x))) (fun z => V z ^ α) atTop (S ∩ A.O) ∧
      ∀ i, (∀ n, MemLp (fun y => D (u n) y (e i) - α * V (A.X y) ^ α * Z y i)
        2 (volume.restrict (ball 0 A.r))) ∧
        Tendsto (fun n => eLpNorm (fun y => D (u n) y (e i) -
          α * V (A.X y) ^ α * Z y i) 2 (volume.restrict (ball 0 A.r))) atTop (𝓝 0) := by
  intro V Z
  obtain ⟨s,hrs,hsR⟩ := exists_between A.hrR
  let W := fun y => higherV (A.T y)
  let g := fun i y => α * W y ^ (α - 2) *
    (A.T y 0 0 * A.dT y i 0 0 + A.T y 0 1 * A.dT y i 0 1)
  have hp := higher_weak_power (da := fun i y => A.dT y i 0 0)
    (db := fun i y => A.dT y i 0 1) α (A.hr.trans hrs) hsR (A.cont 0 0) (A.cont 0 1)
    (fun i => (A.weak i 0 0).1) (fun i => (A.weak i 0 1).1)
    (fun i => (A.weak i 0 0).2) (fun i => (A.weak i 0 1).2)
  obtain ⟨u,hu,hlim,hd⟩ := exists_weak_smooth_approximation
    (f := fun y => W y ^ α) (g := g) A.hr hrs (hp.1.mono ball_subset_closedBall)
    (fun i => (hp.2 i).1) (fun i => (hp.2 i).2)
  have hv (y) (hy : y ∈ ball 0 A.r) : A.Q (A.X y - A.x) = y ∧ W y = V (A.X y) := by
    obtain ⟨_,_,_,_,_,hq,_,_,_,_,_,hw,_⟩ := A.graph y (ball_subset_ball A.hrR.le hy)
    exact ⟨hq,hw⟩
  refine ⟨u,hu,fun n => (hu n).comp (A.Q.contDiff.comp (contDiff_id.sub contDiff_const)),?_,?_⟩
  · rw [A.image]
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with n hn
    rintro _ ⟨y,hy,rfl⟩
    rw [(hv y hy).1, ← (hv y hy).2]
    exact hn y (ball_subset_closedBall hy)
  intro i
  have he (n) : (fun y => D (u n) y (e i) - g i y) =ᵐ[volume.restrict (ball 0 A.r)]
      fun y => D (u n) y (e i) - α * V (A.X y) ^ α * Z y i := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hw : 0 < W y := zero_lt_one.trans_le (one_le_higherV _)
    rw [← (hv y hy).2]
    change _ - g i y = _ - α * W y ^ α *
      ((W y ^ 2)⁻¹ * (A.T y 0 0 * A.dT y i 0 0 + A.T y 0 1 * A.dT y i 0 1))
    simp only [g, Real.rpow_sub hw, Real.rpow_two, div_eq_mul_inv, mul_assoc]
  refine ⟨?_,(hd i).2.congr fun n => eLpNorm_congr_ae (he n)⟩
  intro n
  have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) A.r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hg : MemLp (g i) 2 (volume.restrict (ball 0 A.r)) :=
    (((hp.2 i).1.mono_measure (Measure.restrict_mono_set _
      (ball_subset_ball hrs.le))).mono_exponent (by norm_num))
  have hdu : MemLp (fun y => D (u n) y (e i)) 2 (volume.restrict (ball 0 A.r)) :=
    jo_disk_memLp (((hu n).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn 2
  exact (memLp_congr_ae (he n)).mp (hdu.sub hg)

end RemovableSingularityLean.OneSidedCurvature.HigherFluxChart
