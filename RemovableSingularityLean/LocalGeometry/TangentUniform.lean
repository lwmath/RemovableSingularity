/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentScale
public import RemovableSingularityLean.LocalGeometry.TangentDifferential
import Mathlib.Tactic.Ring

/-!
# Uniform tangent graph and geodesic exponential

§2. The same constant and the same graph serve for short paths
and the geodesic flow. In the frame of the central tangent plane the
endpoint differential has quadratic error in the rescaled length.
The construction is geometric and uses no elliptic regularity input.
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

local notation "I" => Icc (0 : ℝ) 1

/-- A controlled graph admits a geodesic flow on its full velocity
disk when the product of radius and Hessian bound is small. Its
time-one endpoint is injective both in coordinates and in space. -/
theorem IsTangentGraphDisk.exists_exponential (h : IsTangentGraphDisk S x i n u R C)
    (hr : 0 < R) (hc : 0 ≤ C) (hs : R * C ≤ 1 / 4) :
    ∃ z : Plane → ℝ → Plane × Plane,
      (∀ v ∈ ball 0 R, z v 0 = (0, v) ∧ IsIntegralCurveOn (z v) (fun _ => graphSpray u) I ∧
        ∀ s ∈ I, (z v s).1 ∈ ball 0 R) ∧
      ContDiffOn ℝ 1 (Function.uncurry z) (ball 0 R ×ˢ I) ∧
      ContDiffOn ℝ 1 (fun v => (z v 1).1) (ball 0 R) ∧
      InjOn (fun v => (z v 1).1) (ball 0 R) ∧
      InjOn (fun v => tangentGraph x i n u (z v 1).1) (ball 0 R) ∧
      ∀ v ∈ ball 0 R, ‖fderiv ℝ (fun w => (z w 1).1) v - ContinuousLinearMap.id ℝ Plane‖ ≤
        10 * (‖v‖ * C) ^ 2 := by
  have hi := h.injOn
  obtain ⟨_, _, _, h0, hu, _, hh, _⟩ := h
  obtain ⟨z, hz, hzc, he, hj, _, _, hd⟩ :=
    exists_injective_tangent_exp (by simp) hr hu h0 hc hh hs
  have hm : MapsTo (fun v => (z v 1).1) (ball 0 R) (ball 0 R) :=
    fun _ hv => (hz _ hv).2.2 _ (right_mem_Icc.mpr zero_le_one)
  exact ⟨z, hz, hzc, he, hj, hi.comp hj hm, hd⟩

/-- Uniform tangent graph and injectivity at the original scale. The
intrinsic ball is only required to have a compact container in S.
The endpoint estimate uses t = ‖v‖ / L in units of the given scale. -/
theorem exists_uniform_tangent_graph_exp (hS : embedded_surface S) (hx : x ∈ S)
    (hk : IsCompact K) (hKS : K ⊆ S) (hl : 0 < L) (hl' : L ≤ 1) (hc : 0 ≤ C)
    (hi : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal L → q ∈ K)
    (ha : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal L → L * gapBaseCurvature S q ≤ C) :
    let r := tangentFraction C * L
    let B := ball (0 : Plane) r
    let m := gapBaseNormal S x x
    0 < r ∧ ∃ (i : Plane →ₗᵢ[ℝ] Space) (u : Plane → ℝ) (z : Plane → ℝ → Plane × Plane),
      IsTangentGraphDisk S x i m u r (8 * (C / L)) ∧
      (∀ {y : Space} (p : Path x y), range p ⊆ S →
        eVariationOn p.extend I < ENNReal.ofReal r → range p ⊆ tangentGraph x i m u '' B) ∧
      (∀ v ∈ B, z v 0 = (0, v) ∧ IsIntegralCurveOn (z v) (fun _ => graphSpray u) I ∧
        ∀ s ∈ I, (z v s).1 ∈ B) ∧
      ContDiffOn ℝ 1 (Function.uncurry z) (B ×ˢ I) ∧
      ContDiffOn ℝ 1 (fun v => (z v 1).1) B ∧
      InjOn (fun v => (z v 1).1) B ∧ InjOn (fun v => tangentGraph x i m u (z v 1).1) B ∧
      ∀ v ∈ B, ‖fderiv ℝ (fun w => (z w 1).1) v - ContinuousLinearMap.id ℝ Plane‖ ≤
        10 * (8 * C * (‖v‖ / L)) ^ 2 := by
  obtain ⟨i, u, h⟩ := exists_uniform_tangent_disk hS hx hk hKS hl hl' hc hi ha
  have hr := mul_pos (tangentFraction_pos hc) hl
  obtain ⟨z, hz, hzc, he, hj, hj', hd⟩ :=
    h.exists_exponential hr (by positivity) (tangentFraction_small hc hl hl').2.2
  refine ⟨hr, i, u, z, h, fun _ hp ht => h.path_subset hp ht, hz, hzc, he, hj, hj', ?_⟩
  intro v hv
  exact (hd v hv).trans_eq (by ring)

end RemovableSingularityLean.LocalGeometry
