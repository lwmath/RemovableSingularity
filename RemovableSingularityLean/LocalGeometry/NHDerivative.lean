/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHBound
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Differentiating the normal intersection equation

§2. Keep the difference of the two gradients at the same
base point separate from the change along the horizontal shift.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem nh_derivative {u v t a : E → ℝ} {N : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v (x + t x • N x))
    (hv' : ContDiffAt ℝ 2 v x) (ht : ContDiffAt ℝ 1 t x)
    (hN : ContDiffAt ℝ 1 N x) (ha : ContDiffAt ℝ 1 a x)
    (he : ∀ᶠ z in 𝓝 x, u z + t z * a z = v (z + t z • N z))
    (hp : 1/2 ≤ a x - D v (x + t x • N x) (N x)) :
    let P := D v (x + t x • N x)
    D t x = (a x - P (N x))⁻¹ •
      (D (v-u) x + (P - D v x) + t x • (P.comp (D N x) - D a x)) := by
  intro P
  have hud := (hu.differentiableAt (by decide)).hasFDerivAt
  have hvd := (hv.differentiableAt (by decide)).hasFDerivAt
  have hd := (ht.differentiableAt one_ne_zero).hasFDerivAt
  have hl := hud.fun_add (hd.mul (ha.differentiableAt one_ne_zero).hasFDerivAt)
  have hg := (hasFDerivAt_id (𝕜 := ℝ) x).fun_add (hd.smul
    (hN.differentiableAt one_ne_zero).hasFDerivAt)
  have hr := hvd.comp (f := fun z => z + t z • N z) x hg
  have hdv := ((hv'.differentiableAt (by decide)).hasFDerivAt.sub hud).fderiv
  have hne : a x - P (N x) ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hp).ne'
  apply ContinuousLinearMap.ext
  intro w
  have h := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) w
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul] at h
  rw [hdv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply, smul_eq_mul]
  symm
  rw [← div_eq_inv_mul, div_eq_iff hne]
  unfold P
  linarith only [h]

end RemovableSingularityLean.LocalGeometry
