/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTAnnulus
import RemovableSingularityLean.LocalGeometry.DTGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A disk on which the separation stays above half its central value

§2. Use the gradient estimate on the family of disks of half the
radius. The fraction retained depends only on the ellipticity, coefficient
bound and the factor in the upper bound.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

theorem dt_near_level {ν K B : ℝ} (hν : 0 < ν) (hK : 0 < K) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧
    ∀ {A : E → Mat} {v : E → ℝ} {U : Set E} {x : E} {r : ℝ},
      dtPositive ν K A v U → 0 < r → r ≤ 1 → ball x r ⊆ U →
      (∀ y ∈ ball x r, v y ≤ B * v x) →
      ∀ y ∈ closedBall x (η*r), v x/2 ≤ v y := by
  obtain ⟨C,hC,hgrad⟩ := dt_gradient hν hK
  let η := min (1/2) (1/(4*C*B))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/2 := min_le_left _ _
  refine ⟨η,hη,hη',?_⟩
  intro A v U x r h hr hr' hu hv y hy
  have hx := h.1 x (hu (mem_ball_self hr))
  let L := C * (B * v x) / (r/2)
  have hL : 0 < L := by unfold L; positivity
  have hsub : closedBall x (η*r) ⊆ closedBall x (r/2) :=
    closedBall_subset_closedBall (by nlinarith)
  have hs : closedBall x (η*r) ⊆ U :=
    hsub.trans ((closedBall_subset_ball (by linarith : r/2 < r)).trans hu)
  have hd (z) (hz : z ∈ closedBall x (η*r)) : ‖D v z‖ ≤ L := by
    have hz' := mem_closedBall.mp (hsub hz)
    have hzx : ball z (r/2) ⊆ ball x r := fun w hw =>
      mem_ball.mpr (by linarith only [dist_triangle w z x, mem_ball.mp hw, hz'])
    have hw := hzx.trans hu
    exact (le_div_iff₀ (half_pos hr)).mpr (hgrad A v z (r/2) (B*v x) (half_pos hr)
      (by linarith) (mul_pos hB hx) (fun w h' => h.2.1 w (hw h'))
      (fun w h' => by rw [abs_of_pos (h.1 w (hw h'))]; exact hv w (hzx h'))
      (fun w h' => h.2.2.1 w (hw h')) (fun w h' => h.2.2.2.1 w (hw h'))
      (fun w h' => h.2.2.2.2.1 w (hw h'))
      (fun w h' t ht => h.2.2.2.2.2 w (hw h') t (hw ht)))
  have hb := (convex_closedBall x (η*r)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := v) (fun z hz => (h.2.1 z (hs hz)).differentiableAt (by decide)) hd
    hy (mem_closedBall_self (by positivity))
  rw [Real.norm_eq_abs, ← dist_eq_norm, dist_comm x y] at hb
  have hl : L * (η*r) ≤ v x / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show η ≤ 1/(4*C*B) from min_le_right ..) hr.le) hL.le) ?_
    unfold L
    exact le_of_eq (by field_simp; ring)
  linarith only [(abs_le.mp hb).2,(mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hL.le).trans hl]

end RemovableSingularityLean.LocalGeometry
