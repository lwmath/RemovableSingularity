/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeIsoMetric
public import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.JOEstimates
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.NormNum

/-!
# Derivative of the reference metric

The third derivative bound controls the joint derivative of the
vertical Hessian. In the chain rule the graph normal contributes
at most the graph Hessian bound.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ

private theorem tube_log_normal {h : E3 → ℝ} {x : E3} {M : ℝ} (hM : 0 ≤ M)
    (hc : ContDiffAt ℝ 2 h x) (hp : 1 ≤ ‖gradient h x‖) (hb : ‖D (gradient h) x‖ ≤ M) :
    let N := leafNormal h
    ‖N x‖ = 1 ∧ ContDiffAt ℝ 1 N x ∧ ‖D N x‖ ≤ M := by
  intro N
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hp)
  have hu : ‖N x‖ = 1 := NormedSpace.norm_normalize hn
  have hg := jo_grad_contdiff hc
  refine ⟨hu, ((hg.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hg, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  calc
    ‖D N x v‖ ≤ ‖gradient h x‖ * ‖D N x v‖ := le_mul_of_one_le_left (norm_nonneg _) hp
    _ = ‖svProj (N x) (D (gradient h) x v)‖ := by
      rw [← (tube_shape_formula hc hn).2.2, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ _ := (tube_proj_le hu _).trans ((D (gradient h) x).le_of_opNorm_le hb v)

/-- Uniform first derivative bound for the vertical Hessian evaluated
at the upward unit normal of the translated graph. -/
theorem tube_log_metric {M : ℝ} (hM : 0 ≤ M) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      tubeChordBounds F J₀ → ∀ {x e : E3} {w : E3 → ℝ}, x ∈ closedBall 0 (1 / 2) →
      ‖e‖ = 1 → ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e) → ‖D w (x - ⟪e,x⟫ • e)‖ ≤ 1 →
      ‖D (D w) (x - ⟪e,x⟫ • e)‖ ≤ M →
      let A := fun y => tubeMetric F y (leafNormal (graphHeight e w) y)
      ContDiffAt ℝ 1 A x ∧ ‖D A x‖ ≤ K := by
  refine ⟨J₀ * max 1 M, mul_pos hJ₀ (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro F hf hjet x e w hx he hw hl hm A
  obtain ⟨hh,hp,hb,_⟩ := tube_height_jet (U := {x}) (w := w) (M := M) he
    (by rintro _ rfl; exact hw) (by rintro _ rfl; exact hl) (by rintro _ rfl; exact hm)
    (mem_singleton x)
  let N := leafNormal (graphHeight e w)
  let Z := fun y => (y,N y)
  obtain ⟨hu,hn,hs⟩ := tube_log_normal hM hh hp.1 hb
  have hg := hf x (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx) (N x)
    (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have h₃ := (hjet x hx (N x) (by rw [show ‖N x‖ = 1 from hu]; exact ⟨by norm_num,le_rfl⟩)).2.2
  let Q := ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℝ) E3
    (toDual ℝ E3).symm.toContinuousLinearMap
  let B := Q ∘ joP F
  have hP : ContDiffAt ℝ 1 (joP F) (Z x) := (white_coefficients_smooth hg).fst
  have hc := Q.contDiff.contDiffAt.comp (Z x) hP
  have hC : ‖D B (Z x)‖ ≤ J₀ := by
    rw [show D B (Z x) = Q.comp (D (joP F) (Z x)) from
      (Q.hasFDerivAt.comp (Z x) (hP.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hJ₀.le fun d => ?_
    have hd := mul_nonneg hJ₀.le (norm_nonneg d)
    refine ContinuousLinearMap.opNorm_le_bound _ hd fun v => ?_
    change ‖(toDual ℝ E3).symm (D (joP F) (Z x) d v)‖ ≤ _
    rw [(toDual ℝ E3).symm.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd (norm_nonneg v)) fun w => ?_
    rw [Real.norm_eq_abs]
    exact joP_deriv_bound hg h₃ d v w
  have hZ : ContDiffAt ℝ 1 Z x := contDiffAt_id.prodMk hn
  have hD : ‖D Z x‖ ≤ max 1 M := by
    have h : HasFDerivAt Z ((ContinuousLinearMap.id ℝ E3).prod (D N x)) x :=
      (hasFDerivAt_id x).prodMk (hn.differentiableAt one_ne_zero).hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max (ContinuousLinearMap.norm_id_le) hs
  change ContDiffAt ℝ 1 (B ∘ Z) x ∧ ‖D (B ∘ Z) x‖ ≤ _
  refine ⟨hc.comp x hZ, ?_⟩
  rw [fderiv_comp x (hc.differentiableAt one_ne_zero) (hZ.differentiableAt one_ne_zero)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hC hD (norm_nonneg _) hJ₀.le)

end RemovableSingularityLean.OneSidedCurvature
