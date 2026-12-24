/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward difference quotients in a graph chart

§2. At a fixed positive step the two derivatives of the
quotient use only two derivatives of the graph. The gradient
converges pointwise to a row of the Hessian as the step decreases.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {u : Plane → ℝ} {x v : Plane} {t R r K : ℝ}

private theorem diff_translate_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} {h : Plane} (hx : DifferentiableAt ℝ F x)
    (hy : DifferentiableAt ℝ F (x + h)) :
    fderiv ℝ (fun z => F (z + h) - F z) x = fderiv ℝ F (x + h) - fderiv ℝ F x := by
  have hd : DifferentiableAt ℝ (fun z => F (z + h)) x :=
    hy.comp x (differentiableAt_id.add_const h)
  rw [fderiv_fun_sub hd hx, fderiv_comp_add_right]

/-- First differential of a translated quotient. -/
theorem graph_quotient_fderiv (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u (x + t • v)) :
    fderiv ℝ (fun y => (u (y + t • v) - u y) / t) x =
      t⁻¹ • (fderiv ℝ u (x + t • v) - fderiv ℝ u x) := by
  simp only [div_eq_inv_mul]
  change fderiv ℝ (t⁻¹ • (fun y => u (y + t • v) - u y)) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply,
    diff_translate_sub (hx.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))]

private theorem graph_hessian_diff (hx : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fderiv ℝ u) x :=
  (hx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- Two derivatives commute with fixed translations and quotients. -/
theorem graph_quotient_hessian (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u (x + t • v))
    (a b : Plane) :
    fderiv ℝ (fderiv ℝ (fun y => (u (y + t • v) - u y) / t)) x a b =
      (fderiv ℝ (fderiv ℝ u) (x + t • v) a b - fderiv ℝ (fderiv ℝ u) x a b) / t := by
  have he : fderiv ℝ (fun y => (u (y + t • v) - u y) / t) =ᶠ[𝓝 x]
      t⁻¹ • (fun y => fderiv ℝ u (y + t • v) - fderiv ℝ u y) := by
    have hc : Tendsto (fun y => y + t • v) (𝓝 x) (𝓝 (x + t • v)) :=
      (continuous_add_const _).continuousAt
    filter_upwards [hx.eventually (by norm_num), hc.eventually (hy.eventually (by norm_num))]
      with y h h'
    exact graph_quotient_fderiv h h'
  erw [he.fderiv_eq, fderiv_const_smul_field (f := fun y => fderiv ℝ u (y + t • v) - fderiv ℝ u y)
    (𝕜 := ℝ) t⁻¹, Pi.smul_apply,
    diff_translate_sub (graph_hessian_diff hx) (graph_hessian_diff hy)]
  simp only [smul_apply, sub_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- Pointwise convergence of the gradient applied to a fixed vector. -/
theorem graph_quotient_gradient_tendsto (hx : ContDiffAt ℝ 2 u x) (v b : Plane) :
    Tendsto (fun t : ℝ => fderiv ℝ (fun y => (u (y + t • v) - u y) / t) x b) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ u) x v b)) := by
  have h := ((graph_hessian_diff hx).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have h' : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using (h'.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
  have hc : Continuous (fun L : Plane →L[ℝ] ℝ => L b) := continuous_id.clm_apply continuous_const
  refine (hc.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [ht.eventually (hx.eventually (by norm_num))] with t hy
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L b) (graph_quotient_fderiv hx hy).symm

end RemovableSingularityLean.LocalGeometry
