/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orthonormal frames for a graph metric

§2. The pullback of the Euclidean metric under a scalar graph is a rank-one
perturbation of the flat metric. Its inverse square root supplies a smooth initial frame,
including at horizontal points. Any orthonormal frame for this metric has a continuous
inverse formula that does not require choosing coordinates.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pullback metric at a point of slope `p`. -/
@[expose] noncomputable def graphMetric (p : E →L[ℝ] ℝ) (v w : E) : ℝ :=
  ⟪v, w⟫ + p v * p w

/-- The pullback metric as a continuous bilinear form. -/
@[expose] noncomputable def graphMetricForm (p : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  B + p.smulRight p

theorem graphMetricForm_apply (p : E →L[ℝ] ℝ) (v w : E) :
    graphMetricForm p v w = graphMetric p v w := rfl

theorem contDiff_graphMetricForm :
    ContDiff ℝ ∞ (graphMetricForm (E := E)) := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  change ContDiff ℝ ∞ (fun p : E →L[ℝ] ℝ => B + p.smulRight p)
  exact contDiff_const.add (contDiff_id.smulRight contDiff_id)

theorem norm_graphFrame_le_one {p : E →L[ℝ] ℝ} {P : E →L[ℝ] E}
    (h : ∀ v w, graphMetric p (P v) (P w) = ⟪v, w⟫) :
    ‖P‖ ≤ 1 := by
  refine P.opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hx := h x x
  rw [graphMetric, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hx
  exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans_eq hx

variable [FiniteDimensional ℝ E]

/-- Symmetric inverse square root of the metric, with no division by the slope norm. -/
@[expose] noncomputable def graphBasis (p : E →L[ℝ] ℝ) : E →L[ℝ] E :=
  let a := (toDual ℝ E).symm p
  let s := Real.sqrt (1 + ‖a‖ ^ 2)
  ContinuousLinearMap.id ℝ E - (s * (1 + s))⁻¹ • p.smulRight a

theorem contDiff_graphBasis : ContDiff ℝ ∞ (graphBasis (E := E)) := by
  have ha : ContDiff ℝ ∞ (fun p : E →L[ℝ] ℝ => (toDual ℝ E).symm p) :=
    (toDual ℝ E).symm.contDiff
  have hs : ContDiff ℝ ∞ (fun p : E →L[ℝ] ℝ => Real.sqrt (1 + ‖(toDual ℝ E).symm p‖ ^ 2)) :=
    (contDiff_const.add (ha.norm_sq ℝ)).sqrt (by intro p; positivity)
  exact contDiff_const.sub (((hs.mul (contDiff_const.add hs)).inv
    (by intro p; positivity)).smul (contDiff_id.smulRight ha))

theorem continuous_graphBasis : Continuous (graphBasis (E := E)) :=
  contDiff_graphBasis.continuous

theorem graphMetric_graphBasis (p : E →L[ℝ] ℝ) (v w : E) :
    graphMetric p (graphBasis p v) (graphBasis p w) = ⟪v, w⟫ := by
  let a := (toDual ℝ E).symm p
  let s := Real.sqrt (1 + ‖a‖ ^ 2)
  have hs : 0 < s := by unfold s; positivity
  have hs' : 0 < 1 + s := by positivity
  have ha (x : E) : ⟪a, x⟫ = p x := toDual_symm_apply
  have hp : p a = s ^ 2 - 1 := by
    rw [← ha, real_inner_self_eq_norm_sq, show s ^ 2 = 1 + ‖a‖ ^ 2 from
      Real.sq_sqrt (by positivity)]
    ring
  let d := (s * (1 + s))⁻¹
  change ⟪v - d • (p v • a), w - d • (p w • a)⟫ +
    p (v - d • (p v • a)) * p (w - d • (p w • a)) = _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    map_sub, map_smul, smul_eq_mul, real_inner_comm a v, ha, hp]
  unfold d
  field_simp
  ring

/-- The metric adjoint of a frame, defined for all slopes and linear maps. -/
@[expose] noncomputable def graphFrameInv (p : E →L[ℝ] ℝ) (P : E →L[ℝ] E) : E →L[ℝ] E :=
  (ContinuousLinearMap.adjoint P).comp
    (ContinuousLinearMap.id ℝ E + p.smulRight ((toDual ℝ E).symm p))

theorem continuous_graphFrameInv :
    Continuous (fun q : (E →L[ℝ] ℝ) × (E →L[ℝ] E) => graphFrameInv q.1 q.2) := by
  have ha : Continuous (fun q : (E →L[ℝ] ℝ) × (E →L[ℝ] E) => (toDual ℝ E).symm q.1) :=
    (toDual ℝ E).symm.continuous.comp continuous_fst
  exact (ContinuousLinearMap.adjoint.continuous.comp continuous_snd).clm_comp
    (continuous_const.add (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
      continuous_fst).clm_apply ha))

theorem inner_graphFrameInv (p : E →L[ℝ] ℝ) (P : E →L[ℝ] E) (v w : E) :
    ⟪graphFrameInv p P v, w⟫ = graphMetric p v (P w) := by
  rw [graphFrameInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, real_inner_smul_left,
    toDual_symm_apply, graphMetric]

variable {p : E →L[ℝ] ℝ} {P : E →L[ℝ] E}

theorem graphFrameInv_left (h : ∀ v w, graphMetric p (P v) (P w) = ⟪v, w⟫) (v : E) :
    graphFrameInv p P (P v) = v :=
  ext_inner_right ℝ fun w => (inner_graphFrameInv p P (P v) w).trans (h v w)

theorem graphFrameInv_right (h : ∀ v w, graphMetric p (P v) (P w) = ⟪v, w⟫) (v : E) :
    P (graphFrameInv p P v) = v := by
  have hinj : Function.Injective P := Function.LeftInverse.injective (graphFrameInv_left h)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective (f := P.toLinearMap)).mp hinj v
  rw [← hx, ContinuousLinearMap.coe_coe, graphFrameInv_left h]

theorem norm_graphFrameInv_le (h : ∀ v w, graphMetric p (P v) (P w) = ⟪v, w⟫) :
    ‖graphFrameInv p P‖ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := by
  refine (graphFrameInv p P).opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have hx := h (graphFrameInv p P x) (graphFrameInv p P x)
  rw [graphFrameInv_right h, graphMetric, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← sq] at hx
  rw [← hx, add_mul, one_mul, ← mul_pow]
  refine add_le_add_right (sq_le_sq.mpr ?_) _
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖p‖ * ‖x‖)]
  exact p.le_opNorm x

end RemovableSingularityLean.LocalGeometry
