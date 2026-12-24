/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal and shape in graph coordinates

§2. Use horizontal and vertical components separately.
With the upward unit normal, its differential is tangent, so its
horizontal part is the shape endomorphism in the graph basis.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

/-- Horizontal component of the upward unit normal. -/
@[expose] noncomputable def graphNormalHorizontal (p : Dual) : E :=
  -(Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • (InnerProductSpace.toDual ℝ E).symm p

/-- Vertical component of the upward unit normal. -/
@[expose] noncomputable def graphNormalVertical (p : Dual) : ℝ :=
  (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹

omit [FiniteDimensional ℝ E] in
theorem graphNormalVertical_pos (p : Dual) : 0 < graphNormalVertical p := by
  unfold graphNormalVertical
  positivity

theorem graphNormal_orthogonal (p : Dual) (w : E) :
    ⟪graphNormalHorizontal p, w⟫ + graphNormalVertical p * p w = 0 := by
  rw [graphNormalHorizontal, graphNormalVertical, real_inner_smul_left,
    InnerProductSpace.toDual_symm_apply]
  ring

theorem graphNormal_unit (p : Dual) :
    ‖graphNormalHorizontal p‖ ^ 2 + graphNormalVertical p ^ 2 = 1 := by
  have h : 0 < 1 + ‖p‖ ^ 2 := by positivity
  rw [graphNormalHorizontal, graphNormalVertical, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (by positivity), LinearIsometryEquiv.norm_map, mul_pow, inv_pow, Real.sq_sqrt h.le]
  field_simp
  ring

private theorem contDiff_dual_sq :
    ContDiff ℝ ∞ (fun p : Dual => ‖p‖ ^ 2) := by
  have h : ContDiff ℝ ∞ (fun p : Dual => (InnerProductSpace.toDual ℝ E).symm p) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff
  simpa only [LinearIsometryEquiv.norm_map] using h.norm_sq ℝ

theorem contDiff_graphNormalVertical :
    ContDiff ℝ ∞ (graphNormalVertical (E := E)) := by
  have h : ContDiff ℝ ∞ (fun p : Dual => 1 + ‖p‖ ^ 2) :=
    contDiff_const.add contDiff_dual_sq
  exact (h.sqrt (fun _ => by positivity)).inv (fun _ => by positivity)

theorem contDiff_graphNormalHorizontal :
    ContDiff ℝ ∞ (graphNormalHorizontal (E := E)) :=
  contDiff_graphNormalVertical.neg.smul
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff

/-- Coordinate matrix of dn in the basis of graph tangent lifts. -/
@[expose] noncomputable def graphShape (p : Dual) (H : Hess) : E →L[ℝ] E :=
  (fderiv ℝ graphNormalHorizontal p).comp H

/-- For a surface the Gauss curvature is the determinant of dn. -/
@[expose] noncomputable def graphGauss (p : Dual) (H : Hess) : ℝ :=
  (graphShape p H).det

theorem continuous_graphGauss :
    Continuous (fun q : Dual × Hess => graphGauss q.1 q.2) :=
  ContinuousLinearMap.continuous_det.comp
    (((contDiff_graphNormalHorizontal.fderiv_right (m := 0) (by simp)).continuous.comp
      continuous_fst).clm_comp continuous_snd)

theorem graphNormal_deriv_tangent (p q : Dual) :
    fderiv ℝ graphNormalVertical p q = p (fderiv ℝ graphNormalHorizontal p q) := by
  let c := fun t : ℝ => p + t • q
  have hc : HasDerivAt c q 0 := by
    simpa only [c, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add p
  have h₀ : c 0 = p := by simp [c]
  have hx := (contDiff_graphNormalHorizontal.differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hc h₀.symm
  have hz := (contDiff_graphNormalVertical.differentiable (by simp) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hc h₀.symm
  have hh := hx.norm_sq.add (hz.mul hz)
  have he := hh.unique (show HasDerivAt
      (fun t => ‖(graphNormalHorizontal ∘ c) t‖ ^ 2 +
        (graphNormalVertical ∘ c) t * (graphNormalVertical ∘ c) t) 0 0 from
    (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t => by simpa only [Function.comp_apply, sq] using graphNormal_unit (c t)))
  simp only [Function.comp_apply, h₀] at he
  apply mul_left_cancel₀ (graphNormalVertical_pos p).ne'
  linarith only [he, graphNormal_orthogonal p (fderiv ℝ graphNormalHorizontal p q)]

/-- Differentiating the actual unit normal gives the tangent lift of
the shape operator, with the convention A = dn. -/
theorem hasFDerivAt_graphNormal {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    let p := fderiv ℝ u x
    let H := fderiv ℝ (fderiv ℝ u) x
    HasFDerivAt (fun y => (graphNormalHorizontal (fderiv ℝ u y),
      graphNormalVertical (fderiv ℝ u y)))
      ((graphShape p H).prod (p.comp (graphShape p H))) x := by
  intro p H
  have hp := (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hx := (contDiff_graphNormalHorizontal.differentiable (by simp) p).hasFDerivAt.comp x
    hp.hasFDerivAt
  have hz := (contDiff_graphNormalVertical.differentiable (by simp) p).hasFDerivAt.comp x
    hp.hasFDerivAt
  have he : (fderiv ℝ graphNormalVertical p).comp H = p.comp (graphShape p H) :=
    ContinuousLinearMap.ext fun v => graphNormal_deriv_tangent p (H v)
  exact hx.prodMk (he ▸ (show HasFDerivAt (graphNormalVertical ∘ fderiv ℝ u)
    ((fderiv ℝ graphNormalVertical p).comp H) x from hz))

end RemovableSingularityLean.LocalGeometry
