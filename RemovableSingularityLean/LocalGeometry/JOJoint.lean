/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiating the full coefficients

§2. Both derivatives are contractions of the same
third derivative of the integrand. Take these derivatives before
restricting any slots to the tangent plane.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {x n : E3}

theorem joP_diff (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n)) :
    DifferentiableAt ℝ (joP F) (x, n) :=
  ((white_coefficients_smooth hg).fst).differentiableAt one_ne_zero

theorem joH_diff (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n)) :
    DifferentiableAt ℝ (joH F) (x, n) :=
  ((white_coefficients_smooth hg).snd).differentiableAt one_ne_zero

private theorem jo_mixed_entry (hg : ContDiffAt ℝ 2 (Function.uncurry F) (x, n))
    (v : E3) :
    ⟪v, D (fun y => gradient (F y) n) x v⟫ =
      D (D (Function.uncurry F)) (x, n) (v, 0) (0, v) := by
  let V := fun y => gradient (F y) n
  let T := fun y => D (Function.uncurry F) (y, n)
  have hc : ContDiffAt ℝ 1 (fun y => D (F y) n) x :=
    hg.fderiv (g := fun _ => n) contDiffAt_const (by decide)
  have hV : ContDiffAt ℝ 1 V x := (toDual ℝ E3).symm.contDiff.contDiffAt.comp x hc
  have he : (toDual ℝ E3 v) ∘ V =ᶠ[𝓝 x] fun y => T y (0, v) := by
    have hu : ContinuousAt (fun y : E3 => (y, n)) x :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hu.eventually (hg.eventually (by simp))] with y hy
    rw [Function.comp_apply, toDual_apply_apply, real_inner_comm, ← toDual_apply_apply]
    have hv := (hy.differentiableAt (by decide)).hasFDerivAt.comp n
      ((hasFDerivAt_const (𝕜 := ℝ) y n).prodMk (hasFDerivAt_id n))
    unfold V
    rw [toDual_gradient]
    change D (Function.uncurry F ∘ (fun u => (y, u))) n v = _
    rw [hv.fderiv]
    rfl
  have h₁ := (toDual ℝ E3 v).hasFDerivAt.comp x
    (hV.differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := ((hg.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) n x))
  have h₃ := h₂.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0 : E3), v) x)
  simpa [V] using congrArg (fun T : E3 →L[ℝ] ℝ => T v)
    ((h₁.fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))).trans h₃.fderiv)

theorem joH_joint (hg : ContDiffAt ℝ 2 (Function.uncurry F) (x, n)) :
    joH F (x, n) =
      ∑ i, D (D (Function.uncurry F)) (x, n) (b₃ i, 0) (0, b₃ i) := by
  unfold joH mixedNormalTrace
  exact Finset.sum_congr rfl fun i _ => jo_mixed_entry hg (b₃ i)

private theorem jo_joint_diff (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n)) :
    DifferentiableAt ℝ (D (D (Function.uncurry F))) (x, n) :=
  ((hg.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero

theorem joP_deriv (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n)) (d : E3 × E3)
    (v w : E3) :
    D (joP F) (x, n) d v w =
      D (D (D (Function.uncurry F))) (x, n) d (0, v) (0, w) := by
  have he : (fun z => joP F z v w) =ᶠ[𝓝 (x,n)]
      fun z => D (D (Function.uncurry F)) z (0, v) (0, w) := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact chart_vertical_hessian (hz.of_le (by decide)) v w
  have h₁ := ((joP_diff hg).hasFDerivAt.clm_apply (hasFDerivAt_const v (x,n))).clm_apply
    (hasFDerivAt_const w (x,n))
  have h₂ := ((jo_joint_diff hg).hasFDerivAt.clm_apply
    (hasFDerivAt_const ((0 : E3),v) (x,n))).clm_apply (hasFDerivAt_const ((0 : E3),w) (x,n))
  simpa using congrArg (fun T : (E3 × E3) →L[ℝ] ℝ => T d)
    ((h₁.fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))).trans h₂.fderiv)

theorem joH_deriv (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n)) (d : E3 × E3) :
    D (joH F) (x, n) d =
      ∑ i, D (D (D (Function.uncurry F))) (x, n) d (b₃ i, 0) (0, b₃ i) := by
  let T := D (D (Function.uncurry F))
  have he : joH F =ᶠ[𝓝 (x,n)] fun z => ∑ i, T z (b₃ i, 0) (0, b₃ i) := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact joH_joint (hz.of_le (by decide))
  have h (i : Fin 3) := ((jo_joint_diff hg).hasFDerivAt.clm_apply
    (hasFDerivAt_const (b₃ i,(0 : E3)) (x,n))).clm_apply
      (hasFDerivAt_const ((0 : E3),b₃ i) (x,n))
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h i
  rw [he.fderiv_eq (𝕜 := ℝ), hs.fderiv]
  simp

end RemovableSingularityLean.LocalGeometry
