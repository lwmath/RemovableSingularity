/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.ChartHessian
public import RemovableSingularityLean.RemovalCriteria.RadialBarrier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Components of the joint Hessian in the graph equation

§2. Identify the mixed trace and vertical Hessian
with the mixed and vertical components of the same joint Hessian.
This also controls their differences for two different graph jets.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace

local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Joint" => (E3 × E3) →L[ℝ] (E3 × E3) →L[ℝ] ℝ

variable {F : E3 → E3 → ℝ} {x n : E3}

private theorem mixed_entry_identity (h : ContDiffAt ℝ 2 (Function.uncurry F) (x, n))
    (v : E3) :
    ⟪v, fderiv ℝ (fun y => gradient (F y) n) x v⟫ =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n) (v, 0) (0, v) := by
  let g := fun y => gradient (F y) n
  let H := fun y => fderiv ℝ (Function.uncurry F) (y, n)
  have hc : ContDiffAt ℝ 1 (fun y => fderiv ℝ (F y) n) x :=
    h.fderiv (g := fun _ => n) contDiffAt_const (by decide)
  have hg : ContDiffAt ℝ 1 g x := (toDual ℝ E3).symm.contDiff.contDiffAt.comp x hc
  have hd := (toDual ℝ E3 v).hasFDerivAt.comp x
    (hg.differentiableAt one_ne_zero).hasFDerivAt
  have he : (toDual ℝ E3 v) ∘ g =ᶠ[𝓝 x] fun y => H y (0, v) := by
    have hu : ContinuousAt (fun y : E3 => (y, n)) x :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hu.eventually (h.eventually (by simp))] with y hy
    rw [Function.comp_apply, toDual_apply_apply, real_inner_comm, ← toDual_apply_apply]
    have hv := (hy.differentiableAt (by decide)).hasFDerivAt.comp n
      ((hasFDerivAt_const (𝕜 := ℝ) y n).prodMk (hasFDerivAt_id n))
    unfold g
    rw [toDual_gradient]
    change fderiv ℝ (Function.uncurry F ∘ (fun u => (y, u))) n v = _
    rw [hv.fderiv]
    rfl
  have hj := ((h.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) n x))
  have hk := hj.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0 : E3), v) x)
  have hD := congrArg (fun T : E3 →L[ℝ] ℝ => T v)
    ((hd.fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))).trans hk.fderiv)
  simpa [g] using hD

/-- The mixed trace sums one horizontal and one vertical slot in the
joint second derivative. -/
theorem graphbound_trace_identity (h : ContDiffAt ℝ 2 (Function.uncurry F) (x, n)) :
    mixedNormalTrace F x n =
      ∑ i, fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, n) (e i, 0) (0, e i) :=
  Finset.sum_congr rfl fun _ _ => mixed_entry_identity h _

/-- Bounds for the two components of a bilinear form. This estimate
will be applied to the Hessian and to differences of Hessians. -/
theorem graphbound_joint_components {J : Joint} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ} {c : ℝ}
    (hP : ∀ v w : E3, P v w = J (0, v) (0, w))
    (hc : c = ∑ i, J (e i, 0) (0, e i)) :
    ‖P‖ ≤ ‖J‖ ∧ |c| ≤ 3 * ‖J‖ := by
  have h (u v : E3 × E3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖J u v‖ ≤ ‖J‖ := by
    have hh := (J u).le_of_opNorm_le (J.le_opNorm u) v
    rwa [hu, hv, mul_one, mul_one] at hh
  constructor
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg J) fun u hu => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg J) fun v hv => ?_
    rw [hP]
    exact h _ _ (by simp [Prod.norm_def, hu]) (by simp [Prod.norm_def, hv])
  · rw [hc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, ‖J‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.norm_eq_abs]
        exact h _ _ (by simp [Prod.norm_def]) (by simp [Prod.norm_def])
      _ = _ := by simp

end RemovableSingularityLean.LocalGeometry
