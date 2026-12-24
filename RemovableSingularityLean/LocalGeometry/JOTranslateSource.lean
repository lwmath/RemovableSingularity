/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTranslateTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Forcing term for an ambient translation

§2. Contract the differentiated coefficients along the
tangential component of the translation. The normal drift cancels
by the mixed trace identity, leaving only the horizontal derivatives.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

local notation "P₂" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {F : E3 → E3 → ℝ} {x n : E3} {T Y f : Fin 2 → E3}
    {A : E3 →L[ℝ] E3}
variable (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, T i⟫ = 0) (hy : ∀ i, ⟪n, Y i⟫ = 0)
    (hd : ∀ i j, ⟪Y i, T j⟫ = if i = j then 1 else 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪n, f i⟫ = 0)

include hn ht hy hd hf htf in
theorem jo_translate_source (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (A : E3 →L[ℝ] E3) (a : E3) :
    let V := fun j i k => D (joP F) (x, n) (T j, A (T j)) (Y i) (A (T k))
    let B := fun i => A (f i)
    (∑ j, ⟪Y j, a⟫ * (D (joH F) (x, n) (T j, A (T j)) +
      ∑ i, (V j i i - V i i j))) =
      ⟪a, n⟫ * joR F (x, n) f B n - joR F (x, n) f B a := by
  intro V B
  have he (j) : D (joH F) (x, n) (T j, A (T j)) + ∑ i, (V j i i - V i i j) =
      -joR F (x, n) f B (T j) := by
    have hs := jo_dual_shape hn ht hy hd hf htf (D (joP F) (x, n) (T j, A (T j))) A
    have hd' := jo_dual_drift hn ht hy hd hf htf hg hh A (A (T j))
    simp only [V, Finset.sum_sub_distrib, hs, hd']
    rw [show (T j, A (T j)) = (T j, (0 : E3)) + ((0 : E3), A (T j)) by simp]
    simp only [joR, B, map_add, add_apply, Finset.sum_add_distrib]
    ring
  simp only [he]
  have h := congrArg (joR F (x, n) f B) (jo_dual_expand hn ht hy hd a)
  have hsub : (a - ⟪n,a⟫ • n, (0 : E3)) = (a, (0 : E3)) - ⟪n,a⟫ • (n, (0 : E3)) := by
    ext1 <;> simp
  have he' : ((∑ i, ⟪Y i, a⟫ • T i), (0 : E3)) = ∑ i, ⟪Y i, a⟫ • (T i, (0 : E3)) := by
    ext1 <;> simp [Fin.sum_univ_two]
  simp only [joR, he', hsub] at h
  simp only [joR, Fin.sum_univ_two, map_add, map_sub, map_smul,
    add_apply, smul_apply, sub_apply, smul_eq_mul, real_inner_comm n a] at h ⊢
  linear_combination -h

end RemovableSingularityLean.LocalGeometry
