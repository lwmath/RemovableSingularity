/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import RemovableSingularityLean.LocalGeometry.JODrift
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Translation fields and reciprocal traces

§2. Replace the tangent orthonormal frame in the drift
and potential contractions by the coordinate vectors and their
reciprocals. The position and normal variables vary together along
each tangent vector.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

open ContinuousLinearMap
local notation "P₂" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {F : E3 → E3 → ℝ} {x n : E3} {T Y f : Fin 2 → E3}
    {A : E3 →L[ℝ] E3}
variable (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, T i⟫ = 0) (hy : ∀ i, ⟪n, Y i⟫ = 0)
    (hd : ∀ i j, ⟪Y i, T j⟫ = if i = j then 1 else 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪n, f i⟫ = 0)

include hn ht hy hd hf htf in
theorem jo_dual_trace (Q : P₂) : (∑ i, Q (T i) (Y i)) = ∑ i, Q (f i) (f i) := by
  have he (i) : ∑ j, ⟪T i, f j⟫ • f j = T i := jo_tangent_expansion hn hf htf (ht i)
  have he' (j) : ∑ i, ⟪T i, f j⟫ • Y i = f j := by
    have hr (i k) : ⟪T i, Y k⟫ = if i = k then 1 else 0 := by
      rw [real_inner_comm, hd]
      by_cases h : i = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [jo_dual_expand hn hy ht hr, htf, zero_smul, sub_zero]
  calc
    _ = ∑ i, Q (∑ j, ⟪T i, f j⟫ • f j) (Y i) := by simp only [he]
    _ = ∑ j, Q (f j) (∑ i, ⟪T i, f j⟫ • Y i) := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
    _ = _ := by simp only [he']

include hn ht hy hd hf htf in
theorem jo_dual_shape (P : P₂) (A : E3 →L[ℝ] E3) :
    (∑ i, P (Y i) (A (T i))) = ∑ i, P (f i) (A (f i)) :=
  jo_dual_trace hn ht hy hd hf htf (P.flip.comp A)

include hn ht hy hd hf htf in
theorem jo_dual_drift (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (A : E3 →L[ℝ] E3) (g : E3) :
    (∑ i, D (joP F) (x, n) (T i, A (T i)) (Y i) g) =
      D (joH F) (x, n) (0, g) + ∑ i, D (joP F) (x, n) (0, g) (f i) (A (f i)) := by
  let L := (D (joP F) (x, n)).comp ((ContinuousLinearMap.id ℝ E3).prod A)
  let Q : P₂ := (compL ℝ E3 (E3 →L[ℝ] ℝ) ℝ (apply ℝ ℝ g)).comp L
  exact (jo_dual_trace hn ht hy hd hf htf Q).trans
    (jo_drift hg hh hn hf htf (fun i => A (f i)) g)

include hn ht hy hd hf htf in
theorem jo_dual_square (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A n = 0) (P : P₂) :
    (∑ i, ∑ j, ⟪Y j, A (T i)⟫ * P (Y i) (A (T j))) = ∑ i, P (A (f i)) (A (f i)) := by
  have ha (v) : ⟪n, A v⟫ = 0 := by rw [← hA, hz, inner_zero_left]
  calc
    _ = ∑ i, P (Y i) (A (A (T i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := jo_dual_expand hn ht hy hd (A (T i))
      rw [ha, zero_smul, sub_zero] at h
      conv_rhs => rw [← h, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = ∑ i, P (f i) (A (A (f i))) := jo_dual_shape hn ht hy hd hf htf P (A.comp A)
    _ = _ := by
      have hs i j : ⟪A (f i), f j⟫ = ⟪A (f j), f i⟫ := by rw [hA, real_inner_comm]
      rw [← jo_trace_square hn hf htf (fun i => ha (f i)) hs P]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := congrArg A (jo_tangent_expansion hn hf htf (ha (f i)))
      simp only [map_sum, map_smul] at h
      rw [h]

end RemovableSingularityLean.LocalGeometry
