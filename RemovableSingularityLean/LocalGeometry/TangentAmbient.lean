/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentUniform
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-!
# Ambient meaning of the geodesic exponential

§2. The lifted geodesic has the specified initial velocity,
constant ambient speed and normal ambient acceleration. All time
derivatives are relative to the closed segment.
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

local notation "G" => tangentGraph x i n u
local notation "I" => Icc (0 : ℝ) 1

private theorem tangent_lift_inner (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (a b : Plane) (p q : ℝ) :
    ⟪i a + p • n, i b + q • n⟫ = ⟪a, b⟫ + p * q := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, hi b, real_inner_comm n (i a), hi a, i.inner_map_map]
  ring

theorem tangentGraph_metric (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hu : DifferentiableAt ℝ u a) (v w : Plane) :
    ⟪fderiv ℝ G a v, fderiv ℝ G a w⟫ = graphMetric (fderiv ℝ u a) v w := by
  rw [fderiv_tangentGraph_apply x i n hu, fderiv_tangentGraph_apply x i n hu]
  exact tangent_lift_inner hn hi _ _ _ _

/-- At time zero the tangent frame identifies the initial velocity.
The actual trajectory on the surface has normal acceleration. -/
theorem IsTangentGraphDisk.ambient_geodesic (h : IsTangentGraphDisk S x i n u R C)
    {z : ℝ → Plane × Plane} {v : Plane} (he : z 0 = (0, v))
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I)
    (hm : ∀ t ∈ I, (z t).1 ∈ ball 0 R) :
    let γ := fun t => G (z t).1
    let V := fun t => fderiv ℝ G (z t).1 (z t).2
    γ 0 = x ∧ V 0 = i v ∧ ∀ t ∈ I, γ t ∈ S ∧ HasDerivWithinAt γ (V t) I t ∧
      ‖V t‖ = ‖v‖ ∧ ∃ A, HasDerivWithinAt V A I t ∧ ∀ w, ⟪A, fderiv ℝ G (z t).1 w⟫ = 0 := by
  intro γ V
  obtain ⟨hn, hi, h0, hd, hu, _, _, _, _, _, hmap, _⟩ := h
  have hc (t : ℝ) (ht : t ∈ I) := hu.contDiffAt (isOpen_ball.mem_nhds (hm t ht))
  have hdiff (t : ℝ) (ht : t ∈ I) := (hc t ht).differentiableAt (by decide)
  refine ⟨by simp [γ, he, tangentGraph, h0], ?_, ?_⟩
  · have hh := hdiff 0 (left_mem_Icc.mpr zero_le_one)
    rw [he] at hh
    simp [V, he, fderiv_tangentGraph_apply x i n hh, hd]
  intro t ht
  have hpos : HasDerivWithinAt (fun s => (z s).1) (z t).2 I t :=
    (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hγ := (differentiableAt_tangentGraph x i n (hdiff t ht)).hasFDerivAt
    |>.comp_hasDerivWithinAt t hpos
  refine ⟨(hmap _ (hm t ht)).1, hγ, ?_, ?_⟩
  · have heq := graphMetric_velocity_eq_initial isOpen_ball hu hz hm ht
    rw [← tangentGraph_metric (x := x) hn hi (hdiff t ht) _ _, real_inner_self_eq_norm_sq,
      he, graphMetric, hd, real_inner_self_eq_norm_sq] at heq
    simp only [zero_apply, zero_mul, add_zero] at heq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
  let p := fun s => fderiv ℝ u (z s).1
  let q := fderiv ℝ (fderiv ℝ u) (z t).1 (z t).2
  let b := -graphConnection (p t) q (z t).2
  have hv : HasDerivWithinAt (fun s => (z s).2) b I t :=
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hp : HasDerivWithinAt p q I t :=
    ((hc t ht).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
      |>.hasFDerivAt.comp_hasDerivWithinAt t hpos
  have hV := (i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hv).add
    ((hp.clm_apply hv).smul_const n)
  refine ⟨i b + (q (z t).2 + p t b) • n,
    hV.congr_of_mem (fun s hs => fderiv_tangentGraph_apply x i n (hdiff s hs) _) ht, ?_⟩
  intro w
  rw [fderiv_tangentGraph_apply x i n (hdiff t ht), tangent_lift_inner hn hi]
  have hproj := graphConnection_projection (p t) q b (z t).2 w
  rw [show b + graphConnection (p t) q (z t).2 = 0 from neg_add_cancel _] at hproj
  rw [graphMetric, inner_zero_left, map_zero, zero_mul, zero_add] at hproj
  rw [add_comm (q (z t).2) (p t b)]
  exact hproj.symm

end RemovableSingularityLean.LocalGeometry
