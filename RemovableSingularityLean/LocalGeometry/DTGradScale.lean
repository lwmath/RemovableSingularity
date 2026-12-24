/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLScale
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling a linear equation for a sheet difference

In §2 the contraction of the Hessian is bounded by the height
and gradient. The two lower orders acquire a quadratic and a linear
factor, respectively, under a dilation of scale at most one.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- The two dilations act on the position and the value independently. -/
theorem dt_gradient_scale (v : Plane → ℝ) (a : Plane) (c s : ℝ) :
    let α := fun z => a + s • z
    let w := fun z => c * v (α z)
    (∀ z, D w z = c • s • D v (α z)) ∧
    (∀ z, D (D w) z = c • s • s • D (D v) (α z)) := by
  intro α w
  have hw : D w = c • s • (fun z => D v (α z)) := by
    change D (c • (fun z => v (a + s • z))) = _
    rw [fderiv_const_smul_field]
    ext1 z
    rw [Pi.smul_apply, fderiv_comp_smul (f := fun z => v (a + z)), fderiv_comp_add_left]
    rfl
  refine ⟨congrFun hw, fun z => ?_⟩
  rw [hw]
  let g := fun z => D v (α z)
  have he := fderiv_const_smul_field (𝕜 := ℝ) (f := s • g) c
  have he' := fderiv_const_smul_field (𝕜 := ℝ) (f := g) s
  refine (congrFun he z).trans ?_
  rw [Pi.smul_apply, he', Pi.smul_apply]
  unfold g
  unfold α
  rw [fderiv_comp_smul (f := fun z => D v (a + z)),
    fderiv_comp_add_left]

/-- From a pointwise lower order bound to a bounded right hand side
on a selected disk. The coefficient matrix is unchanged at corresponding points. -/
theorem dt_gradient_trace {K c s : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hs : 0 < s) (hs' : s ≤ 1) (v : Plane → ℝ) (a z : Plane) (A : Mat) :
    let α := fun z => a + s • z
    let w := fun z => c * v (α z)
    c * |v (α z)| ≤ 1 → c * (s * ‖D v (α z)‖) ≤ 2 →
    |∑ i, ∑ j, A i j * D (D v) (α z) (e i) (e j)| ≤ K * (|v (α z)| + ‖D v (α z)‖) →
    |∑ i, ∑ j, A i j * D (D w) z (e i) (e j)| ≤ 3 * K := by
  intro α w hv hg he
  have hh (i j : Fin 2) :
      A i j * D (D w) z (e i) (e j) =
        c * (s * s) * (A i j * D (D v) (α z) (e i) (e j)) := by
    rw [(dt_gradient_scale v a c s).2 z]
    simp only [smul_apply, smul_eq_mul, α]
    ring
  simp only [hh, ← Finset.mul_sum, abs_mul, abs_of_pos (show 0 < c * (s*s) by positivity)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ c * (s*s))).trans ?_
  have h₁ : s * (s * (c * |v (α z)|)) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) hs').trans
      ((mul_le_of_le_one_left (by positivity) hs').trans hv)
  have h₂ : s * (c * (s * ‖D v (α z)‖)) ≤ 2 :=
    (mul_le_of_le_one_left (by positivity) hs').trans hg
  linarith only [mul_le_mul_of_nonneg_left h₁ hK.le, mul_le_mul_of_nonneg_left h₂ hK.le]

end RemovableSingularityLean.LocalGeometry
