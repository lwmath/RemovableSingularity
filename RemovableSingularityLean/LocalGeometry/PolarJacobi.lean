/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarFrame
public import RemovableSingularityLean.LocalGeometry.GraphVariation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Scalar angular Jacobi equation along a graph geodesic

§2. In the parallel frame the component along the transverse
unit vector solves the scalar equation. Uniqueness for the linear system
shows that this component determines the entire Jacobi pair. The result
applies at zeros of the scalar as well.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℝ}
local notation "I" => Icc (-T) T

private theorem inner_neg_surfaceJacobiOperator (k : ℝ) {a b : E} (ha : ‖a‖ = 1)
    (hab : ⟪a, b⟫ = 0) (x : E) :
    ⟪b, -(surfaceJacobiOperator k a) x⟫ = -k * ⟪b, x⟫ := by
  simp only [surfaceJacobiOperator, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    rankOne_apply, inner_neg_right, inner_sub_right, real_inner_smul_right,
    real_inner_comm a b, ha, hab, one_pow, one_mul, mul_zero, sub_zero, neg_mul]

/-- Transverse initial data remain in the transverse line. The scalar and
its derivative come from the same solution of the Jacobi system. -/
theorem exists_transverse_surface_jacobi {k : ℝ → ℝ} {a b : E} {W : ℝ → E × E}
    (hT : 0 < T) (hk : ContinuousOn k I) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (h0 : W 0 = (0, b)) (hx : ∀ t ∈ I, HasDerivAt (fun s => (W s).1) (W t).2 t)
    (hy : ∀ t ∈ I, HasDerivAt (fun s => (W s).2) (-(surfaceJacobiOperator (k t) a) (W t).1) t) :
    ∃ j d : ℝ → ℝ, j 0 = 0 ∧ d 0 = 1 ∧ (∀ t ∈ I, HasDerivAt j (d t) t) ∧
      (∀ t ∈ I, HasDerivAt d (-k t * j t) t) ∧ ∀ t ∈ I, W t = (j t • b, d t • b) := by
  let j := fun t => ⟪b, (W t).1⟫
  let d := fun t => ⟪b, (W t).2⟫
  have hj0 : j 0 = 0 := by simp only [j, h0, inner_zero_right]
  have hd0 : d 0 = 1 := by simp only [d, h0, real_inner_self_eq_norm_sq, hb, one_pow]
  have hj (t : ℝ) (ht : t ∈ I) : HasDerivAt j (d t) t :=
    (innerSL ℝ b).hasFDerivAt.comp_hasDerivAt t (hx t ht)
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt d (-k t * j t) t :=
    ((innerSL ℝ b).hasFDerivAt.comp_hasDerivAt t (hy t ht)).congr_deriv
      (inner_neg_surfaceJacobiOperator (k t) ha hab (W t).1)
  refine ⟨j, d, hj0, hd0, hj, hd, ?_⟩
  have hA : ContinuousOn (fun t => surfaceJacobiOperator (k t) a) I :=
    continuous_surfaceJacobiOperator.comp_continuousOn (hk.prodMk continuousOn_const)
  have he : EqOn W (fun t => (j t • b, d t • b)) I := by
    refine eqOn_linear_solution_Icc hT (continuous_graphJacobiBlock.comp_continuousOn hA)
      (fun t ht => ((hx t ht).prodMk (hy t ht)).hasDerivWithinAt) ?_ ?_
    · intro t ht
      have h : HasDerivAt (fun s => d s • b) (-(surfaceJacobiOperator (k t) a) (j t • b)) t := by
        refine ((hd t ht).smul_const b).congr_deriv ?_
        rw [map_smul, surfaceJacobiOperator_transverse _ hab, ha, one_pow, mul_one,
          neg_mul, neg_smul, mul_comm, mul_smul]
      exact (((hj t ht).smul_const b).prodMk h).hasDerivWithinAt
    · rw [h0, hj0, hd0, zero_smul, one_smul]
  exact fun _ ht => he ht

variable [FiniteDimensional ℝ E] {U : Set E} {u : E → ℝ} {z : ℝ → E × E}
  {P : ℝ → E →L[ℝ] E} {Z : ℝ → E × E →L[ℝ] E × E}

/-- Along a ray initially directed by the unit vector `a`, the variation in
the orthogonal unit direction `b` is the scalar Jacobi solution times the
parallel vector `P t b` in graph coordinates. -/
theorem exists_graph_angular_jacobi (hT : 0 < T) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hz : IsIntegralCurveOn z (fun _ => graphSpray u) I) (hm : ∀ t ∈ I, (z t).1 ∈ U)
    (hP : IsGraphParallel u z P T) (hZ : IsGraphJacobi u z P Z T)
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (hv : (z 0).2 = graphBasis (fderiv ℝ u (z 0).1) a) :
    ∃ j d : ℝ → ℝ, j 0 = 0 ∧ d 0 = 1 ∧ (∀ t ∈ I, HasDerivAt j (d t) t) ∧
      (∀ t ∈ I, HasDerivAt d (-graphRayCurvature u z t * j t) t) ∧
      ∀ t ∈ I, (z t).2 = P t a ∧
        (graphVariation u z P Z t (0, graphBasis (fderiv ℝ u (z 0).1) b)).1 = j t • P t b := by
  let w : E × E := (0, graphBasis (fderiv ℝ u (z 0).1) b)
  have h0 : Z 0 w = (0, b) := by
    simp only [w, hZ.1, graphToFrame, graphFrameIn_apply, hP.1, map_zero, add_zero,
      graphFrameInv_left (graphMetric_graphBasis _)]
  have he := hP.velocity_eq hT ho hu hz hm hv
  have hk := continuousOn_graphRayCurvature ho hu hz.continuousOn hm
  obtain ⟨j, d, hj0, hd0, hj, hd, hw⟩ := exists_transverse_surface_jacobi
    (W := fun t => Z t w) hT hk ha hb hab h0 (hZ.2.1 w) (fun t ht => by
      rw [← hP.curvatureMatrix_eq ho hu hz hm ht (he t ht)]
      exact hZ.2.2 w t ht)
  refine ⟨j, d, hj0, hd0, hj, hd, fun t ht => ⟨he t ht, ?_⟩⟩
  change P t (Z t w).1 = j t • P t b
  rw [hw t ht, map_smul]

end RemovableSingularityLean.LocalGeometry
