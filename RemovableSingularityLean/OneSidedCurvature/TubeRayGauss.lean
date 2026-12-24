/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
public import RemovableSingularityLean.OneSidedCurvature.MassGaussBound
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
import RemovableSingularityLean.OneSidedCurvature.PatchEquation
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform upper curvature bound for the tube area estimate

§4. At a unit normal the joint Hessian bound controls
both the tangential coefficients and the mixed trace. The stationary
equation then gives a common upper bound for the Gauss curvature.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry FiniteGenus
open scoped RealInnerProductSpace ContDiff

local notation "B" => ball (0 : E3) 1

theorem tube_ray_gauss {l : ℝ} (hl : 0 < l) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3}, embedded_surface S → massStationary F S →
      ∀ x ∈ S, x ∈ closedBall 0 (1 / 2) →
        massGauss S x ≤ H ∧ |massGauss S x| ≤ gapBaseCurvature S x ^ 2 := by
  refine ⟨(3 * J₀) ^ 2 / (2 * l ^ 2),by positivity,?_⟩
  intro F hb hh hf hell hjet S hs hstat x hx hx'
  refine ⟨?_,(mass_gauss_abs_le hs hx).trans (half_le_self (sq_nonneg _))⟩
  have hxB : x ∈ B := closedBall_subset_ball (by norm_num) hx'
  obtain ⟨n,φ,h⟩ := exists_normal_chart hs hx
  obtain ⟨ν,hν,hd,hu,ht⟩ := h.oriented_normal hs
  have hd' := hd.differentiableAt one_ne_zero
  have hg := hf x hxB n (norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero))
  have h₂ := (hjet x hx' n (by rw [h.1]; exact ⟨by norm_num,le_rfl⟩)).2.1
  have hP (v) (hv : ⟪n,v⟫ = 0) : l * ‖v‖ ^ 2 ≤ joP F (x,n) v v ∧
      joP F (x,n) v v ≤ J₀ * ‖v‖ ^ 2 := by
    refine ⟨hell x hxB n h.1 v hv,?_⟩
    rw [sq,← mul_assoc]
    exact (le_abs_self _).trans (joP_bound hg h₂ v v)
  obtain ⟨W,hW,hxW,hw⟩ := hstat x ⟨hx,hxB⟩
  obtain ⟨b,hb'⟩ := stationary_shape_bound_on hs h hxB hν hd' ht hl hb hh
    (fun y hy z hz => (hf y hy z hz).of_le (by decide)) hP hW hw hxW (joH_bound hg h₂)
  rw [massGauss_eq_normalMatrix hs h hu.self_of_nhds hd' ht b]
  exact hb'.trans (sub_le_self _ (by positivity))

end RemovableSingularityLean.OneSidedCurvature
