/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinCompact
public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Graph charts and compact interior balls

§2. The intrinsic distance is the infimum of variations of continuous
paths on the surface. The compactness hypothesis concerns an entire short
intrinsic ball, including the competitors, in one graph chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open OneSidedCurvature
open scoped ENNReal NNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {u : E → ℝ} {U K : Set E} {X : E → Space} {S : Set Space}
  {x y : E} {R T : ℝ}

/-- A graph patch with its induced metric and the base projection estimate. -/
@[expose] def IsMetricGraph (u : E → ℝ) (U : Set E) (X : E → Space) (S : Set Space) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 2 u U ∧ ContDiffOn ℝ 1 X U ∧ MapsTo X U S ∧
  (∀ a ∈ U, ∀ b ∈ U, dist a b ≤ dist (X a) (X b)) ∧
  ∀ a ∈ U, ∀ v w, ⟪fderiv ℝ X a v, fderiv ℝ X a w⟫ = graphMetric (fderiv ℝ u a) v w

/-- Compact containment of the short ball for the actual surface distance. -/
@[expose] def GraphBallInside (X : E → Space) (S : Set Space) (x : E)
    (R : ℝ) (K : Set E) : Prop :=
  ∀ y ∈ S, intrinsicEDist S (X x) y ≤ ENNReal.ofReal R → y ∈ X '' K

omit [FiniteDimensional ℝ E] in
/-- An orthonormal horizontal frame and vertical normal give such a patch. -/
theorem isMetricGraph_of_frame {i : E →ₗᵢ[ℝ] Space} {n o : Space}
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hn : ‖n‖ = 1)
    (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hm : MapsTo (fun a => o + (i a + u a • n)) U S) :
    IsMetricGraph u U (fun a => o + (i a + u a • n)) S := by
  refine ⟨ho, hu, contDiffOn_const.add (i.toContinuousLinearMap.contDiff.contDiffOn.add
    ((hu.of_le (by decide)).smul contDiffOn_const)), hm, ?_, ?_⟩
  · intro a _ b _
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, add_sub_add_comm,
      ← map_sub, ← sub_smul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm n _, hi, i.norm_map]
    linarith [sq_nonneg ‖(u a - u b) • n‖]
  · intro a ha v w
    have h := ((hu.contDiffAt (ho.mem_nhds ha)).differentiableAt (by decide)).hasFDerivAt
    have hd : HasFDerivAt (fun y => o + (i y + u y • n))
        (i.toContinuousLinearMap + (fderiv ℝ u a).smulRight n) a :=
      (i.toContinuousLinearMap.hasFDerivAt.fun_add (h.smul_const n)).const_add o
    rw [hd.fderiv]
    change ⟪i v + fderiv ℝ u a v • n, i w + fderiv ℝ u a w • n⟫ = _
    rw [inner_add_left, inner_add_right, inner_add_right, i.inner_map_map, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm n (i v),
      hi, hi, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, mul_zero, mul_zero,
      add_zero, zero_add, graphMetric]

omit [FiniteDimensional ℝ E] in
theorem IsMetricGraph.injOn (h : IsMetricGraph u U X S) : InjOn X U := by
  intro a ha b hb he
  exact dist_le_zero.mp ((h.2.2.2.2.1 a ha b hb).trans (by rw [he, dist_self]))

theorem IsMetricGraph.lipschitz_ray (h : IsMetricGraph u U X S) {z : ℝ → E × E}
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, (z t).1 ∈ U)
    (hv : ∀ t ∈ Icc 0 T, graphMetric (fderiv ℝ u (z t).1) (z t).2 (z t).2 = 1) :
    LipschitzOnWith 1 (fun t => X (z t).1) (Icc 0 T) := by
  refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t => fderiv ℝ X (z t).1 (z t).2) ?_ ?_
  · intro t ht
    have hd := (h.2.2.1.contDiffAt (h.1.mem_nhds (hm t ht))).differentiableAt one_ne_zero
    exact hd.hasFDerivAt.comp_hasDerivWithinAt t
      ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht))
  · intro t ht
    have he := (h.2.2.2.2.2 _ (hm t ht) (z t).2 (z t).2).trans (hv t ht)
    rw [real_inner_self_eq_norm_sq] at he
    change ‖fderiv ℝ X (z t).1 (z t).2‖ ≤ 1
    nlinarith

end RemovableSingularityLean.LocalGeometry
