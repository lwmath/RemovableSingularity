/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDisks
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lifting in both directions with one distortion factor

§6. The reverse relation still uses the normal on the
base sheet. Inverting the lower chord bound costs at most twice
the original error when that error is at most one half.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace LocalGeometry NormedSpace
open scoped RealInnerProductSpace ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1 / 2)

/-- A positive step on either normal ray of the first point. -/
@[expose] def tubeNormalStep (T : Set E3) (B : ℝ) (x y : E3) : Prop :=
  ∃ n : E3, (n = gapBaseNormal T x x ∨ n = -gapBaseNormal T x x) ∧
    ∃ s ∈ Ioc (0:ℝ) B, y = x + s • n

theorem tube_normal_lifts {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a ε K : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u)
    (hv : tubeWallUnit T c e a i v) (hu0 : u 0 = 0) (hd0 : fderiv ℝ u 0 = 0)
    (hε : ε ∈ Ioc (0:ℝ) (1 / 1572))
    (hgap : ∀ x ∈ ball 0 1, a * (v x - u x) ≤ K)
    (hp : tubeNormalPatch T c e a i u v ε) :
    let y := c + a • (i 0 + v 0 • e)
    let L := (1 + 1572 * ε).toNNReal
    tubePathLift T c y (a / 8) L (tubeNormalStep T (6 * K)) ∧
    tubePathLift T y c (a / 8) L (fun z p => tubeNormalStep T (6 * K) p z) := by
  intro y L
  let g := fun x => c + a • (i x + u x • e)
  obtain ⟨h,hg,hh,hcov,hcov',hm,hchord⟩ :=
    tube_normal_disks hT ha he hi hu hv hu0 hd0 hε hgap hp
  have hc : (L : ℝ) = 1 + 1572 * ε := Real.coe_toNNReal _ (by have := hε.1; positivity)
  have he' : 786 * ε ≤ 1 / 2 := by linarith only [hε.2]
  have h₁ (x) (hx : x ∈ D) (z) (hz : z ∈ D) :
      dist (h x) (h z) ≤ L * dist (g x) (g z) := by
    rw [hc]
    have hb := (abs_le.mp (hchord x hx z hz)).2
    change dist (h x) (h z) - dist (g x) (g z) ≤ 786 * ε * dist (g x) (g z) at hb
    linarith only [hb,mul_nonneg hε.1.le (dist_nonneg (x := g x) (y := g z))]
  have h₂ (x) (hx : x ∈ D) (z) (hz : z ∈ D) :
      dist (g x) (g z) ≤ L * dist (h x) (h z) := by
    rw [hc]
    have hb := (abs_le.mp (hchord x hx z hz)).1
    change -(786 * ε * dist (g x) (g z)) ≤ dist (h x) (h z) - dist (g x) (g z) at hb
    have hl : dist (g x) (g z) ≤ 2 * dist (h x) (h z) := by
      linarith only [hb,mul_le_mul_of_nonneg_right he' (dist_nonneg (x := g x) (y := g z))]
    linarith only [hb,mul_le_mul_of_nonneg_left hl hε.1.le]
  change g 0 = c at hg
  change h 0 = y at hh
  change ∀ z, intrinsicEDist T c z < ENNReal.ofReal (a / 8) → z ∈ g '' D at hcov
  change ∀ z, intrinsicEDist T y z < ENNReal.ofReal (a / 8) → z ∈ h '' D at hcov'
  rw [← hg] at hcov
  rw [← hh] at hcov'
  have hf : tubePathLift T (g 0) (h 0) (a / 8) L (tubeNormalStep T (6 * K)) :=
    tube_normal_path (R := tubeNormalStep T (6 * K)) hcov
      (fun x hx => (hm x hx).2) h₁
  have hr : tubePathLift T (h 0) (g 0) (a / 8) L (fun z p => tubeNormalStep T (6 * K) p z) :=
    tube_normal_path (R := fun z p => tubeNormalStep T (6 * K) p z) hcov'
      (fun x hx => ⟨(hm x hx).1,(hm x hx).2.2⟩) h₂
  rw [hg,hh] at hf hr
  exact ⟨hf,hr⟩

end RemovableSingularityLean.OneSidedCurvature
