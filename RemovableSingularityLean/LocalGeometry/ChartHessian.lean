/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapNormal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-!
# Fiber Hessian of the chart integrand

§2. Restriction to one fiber freezes the position, the
volume factor and the normal transformation. The two vertical directions
in the joint Hessian are the two transformed fiber directions.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restricting the joint derivative twice to the second factor. -/
theorem chart_vertical_hessian {F : E × E → ℝ} {x n : E} (h : ContDiffAt ℝ 2 F (x, n))
    (v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => F (x, z))) n v w =
      fderiv ℝ (fderiv ℝ F) (x, n) (0, v) (0, w) := by
  let J := fun y : E => (x, y)
  have hc : ContDiffAt ℝ 2 J n := contDiffAt_const.prodMk contDiffAt_id
  have hd : fderiv ℝ J = fun _ => (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E) :=
    funext fun y => ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y)).fderiv
  change fderiv ℝ (fderiv ℝ (F ∘ J)) n v w = _
  rw [fderiv_fderiv_comp_apply (J := J) (p := n) h hc, hd, fderiv_fun_const]
  change _ + (fderiv ℝ F (x, n)) 0 = _
  rw [map_zero, add_zero]
  rfl

/-- Fiber congruence with an arbitrary scalar weight. -/
theorem chart_hessian_congruence {F : E × E → ℝ} {x n : E} {G : V → ℝ}
    {B : E →L[ℝ] V} {c : ℝ} (hF : ContDiffAt ℝ 2 F (x, n))
    (hG : ContDiffAt ℝ 2 G (B n)) (he : ∀ z, F (x, z) = c * G (B z)) (v w : E) :
    fderiv ℝ (fderiv ℝ F) (x, n) (0, v) (0, w) =
      c * fderiv ℝ (fderiv ℝ G) (B n) (B v) (B w) := by
  have hf : (fun z => F (x, z)) = c • (G ∘ B) := funext he
  have hd : fderiv ℝ B = fun _ => B := funext fun _ => B.fderiv
  rw [← chart_vertical_hessian hF, hf, fderiv_const_smul_field]
  erw [fderiv_const_smul_field (f := fderiv ℝ (G ∘ B)) c,
    Pi.smul_apply, smul_apply, smul_apply, smul_eq_mul, fderiv_fderiv_comp_apply hG B.contDiff.contDiffAt,
    hd, fderiv_fun_const]
  change c * (_ + fderiv ℝ G (B n) 0) = _
  rw [map_zero, add_zero]

end RemovableSingularityLean.LocalGeometry
