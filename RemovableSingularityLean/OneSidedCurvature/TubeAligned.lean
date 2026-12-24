/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Aligning a measurable normal for the pointwise comparison

§4. The comparison only uses a sign at the
point in question. No derivative of the choice of sign is taken.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

local notation "B" => ball (0 : E3) 1
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ


theorem tube_aligned_normal {S : Set E3} {x n e : E3} {w : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hn : euclideanUnitNormal S x n)
    (he : ‖e‖ = 1) (hd : DifferentiableAt ℝ (graphHeight e w) x) :
    let N := leafNormal (graphHeight e w) x
    ∃ m : E3, (m = n ∨ m = -n) ∧ ‖m‖ = 1 ∧ 0 ≤ ⟪m,N⟫ ∧
      ‖m - N‖ ≤ 2 * tubeTilt S e w x := by
  intro N
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨h₁,k,hk,hkn⟩ := hn
  have hh : defines_surface_at 1 g S x := ⟨hg.1.of_le (by decide),hg.2⟩
  have ho (v) (hv : fderiv ℝ g x v = 0) : ⟪n,v⟫ = 0 :=
    hkn v ((gap_surface_ker_iff hx hh hk v).mp hv)
  have hu : ‖N‖ = 1 := (graph_height_reference_normal he hd).2.2.2.1
  obtain ⟨m,hm,hm',ha⟩ : ∃ m : E3, (m = n ∨ m = -n) ∧ ‖m‖ = 1 ∧ 0 ≤ ⟪m,N⟫ := by
    rcases le_total 0 ⟪n,N⟫ with h|h
    · exact ⟨n,Or.inl rfl,h₁,h⟩
    exact ⟨-n,Or.inr rfl,(norm_neg n).trans h₁,by rwa [inner_neg_left,neg_nonneg]⟩
  refine ⟨m,hm,hm',ha,?_⟩
  have hm₀ (v) (hv : fderiv ℝ g x v = 0) : ⟪m,v⟫ = 0 := by
    rcases hm with rfl|rfl
    · exact ho _ hv
    rw [inner_neg_left,ho _ hv,neg_zero]
  have htilt : tubeTilt S e w x = ‖N - ⟪m,N⟫ • m‖ :=
    (tubeTilt_eq_normal hs hx hg hm' hm₀ hd).1
  rw [htilt]
  apply le_of_sq_le_sq _ (by positivity)
  have hb := real_inner_le_norm m N
  rw [hm',hu,mul_one] at hb
  rw [mul_pow,norm_sub_sq_real,norm_sub_sq_real,hm',hu,norm_smul,hm',Real.norm_eq_abs,
    mul_one,sq_abs,real_inner_smul_right,real_inner_comm m N]
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr hb),sq_nonneg (1 - ⟪m,N⟫)]

end RemovableSingularityLean.OneSidedCurvature
