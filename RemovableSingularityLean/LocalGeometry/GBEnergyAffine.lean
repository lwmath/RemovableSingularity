/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyAxis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Affine approximation on a disk

§2. Compare the two decompositions of the midpoint
of a coordinate rectangle. Two one-dimensional secants then give a
uniform approximation for a scalar component on the whole disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Metric Set
open scoped Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem energy_rectangle {x : Plane} {s M : ℝ} (hM : 0 ≤ M) {G : Plane → ℝ}
    (hz : ∀ y ∈ closedBall x s, ∀ h : Plane, ‖h‖ ≤ s →
      |G (y+h) + G (y-h) - 2*G y| ≤ M * ‖h‖)
    {u v : Plane} (hu : ‖u‖ ≤ s) (hv : ‖v‖ ≤ s) :
    |G (x + (u+v)) + G x - (G (x+u) + G (x+v))| ≤ 2*(M*s) := by
  let a := (1/2 : ℝ) • (u+v)
  let b := (1/2 : ℝ) • (u-v)
  have ha : ‖a‖ ≤ s := by
    unfold a
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith [norm_add_le u v]
  have hb : ‖b‖ ≤ s := by
    unfold b
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith [norm_sub_le u v]
  have hy : x+a ∈ closedBall x s := by
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have h1 := (hz _ hy a ha).trans (mul_le_mul_of_nonneg_left ha hM)
  have h2 := (hz _ hy b hb).trans (mul_le_mul_of_nonneg_left hb hM)
  rw [show x+a+a = x+(u+v) by unfold a; module, add_sub_cancel_right] at h1
  rw [show x+a+b = x+u by unfold a b; module, show x+a-b = x+v by unfold a b; module] at h2
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2])

/-- Affine approximation error of order s and slopes of order at most 1/s. -/
theorem graphbound_affine {x : Plane} {s M K : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    {G : Plane → ℝ} (hc : ∀ y ∈ closedBall x s, ContinuousAt G y)
    (hb : ∀ y ∈ closedBall x s, |G y| ≤ K)
    (hz : ∀ y ∈ closedBall x s, ∀ h : Plane, ‖h‖ ≤ s →
      |G (y+h) + G (y-h) - 2*G y| ≤ M * ‖h‖) :
    ∃ L : Plane →L[ℝ] ℝ, (∀ i, |L (e i)| * s ≤ K) ∧ ∀ y ∈ closedBall x s,
      |G y - G x - L (y-x)| ≤ 6*(M*s) := by
  choose c hc' he using graphbound_axis hs hM hc hb hz
  let L : Plane →L[ℝ] ℝ := ∑ i, c i • EuclideanSpace.proj i
  have hL (i) : L (e i) = c i := by
    fin_cases i <;> simp [L, EuclideanSpace.basisFun_apply]
  refine ⟨L, fun i => by rw [hL]; exact hc' i, ?_⟩
  intro y hy
  let z := y - x
  have hz' : ‖z‖ ≤ s := mem_closedBall_iff_norm.mp hy
  have hz1 (i) : |z i| ≤ s := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z i).trans hz'
  let u := fun i => z i • e i
  have hu (i) : ‖u i‖ ≤ s := by
    simpa [u, norm_smul, (e).orthonormal.1 i] using hz1 i
  have hsum : u 0 + u 1 = z := by
    simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr, u] using (e).sum_repr z
  have hrect := energy_rectangle hM hz (hu 0) (hu 1)
  have hpos : x+(u 0+u 1) = y := by rw [hsum]; unfold z; abel
  rw [hpos] at hrect
  have he' (i) := he i (z i) (hz1 i)
  have hslope : L (y-x) = c 0 * z 0 + c 1 * z 1 := by
    change L z = _
    conv => lhs; rw [← hsum]
    simp only [u, map_add, map_smul, hL, smul_eq_mul, mul_comm]
  rw [hslope]
  unfold u at hrect
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hrect, abs_le.mp (he' 0), abs_le.mp (he' 1)]

end RemovableSingularityLean.LocalGeometry
