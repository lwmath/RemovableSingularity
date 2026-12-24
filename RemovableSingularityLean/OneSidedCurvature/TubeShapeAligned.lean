/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeColumn
public import RemovableSingularityLean.OneSidedCurvature.TubeShapeDefect
import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An aligned shape operator with small projection error

§2 and §6. Compare the actual projected shape to the scalar
defining Hessian. Preserve one sign across the entire operator.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Metric Set LocalGeometry NormedSpace Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem tube_shape_aligned {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a ε K : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u)
    (hd : ‖D u 0‖ ≤ ε) (hb : ‖D (D u) 0‖ ≤ K) :
    let p := c + a • (i 0 + u 0 • e)
    let P := i.toContinuousLinearMap.adjoint
    let B := gapTangentialShape T (gapBaseNormal T p) p
    ∃ A S : E3 →L[ℝ] E3,
      (∀ w, A w = -i ((toDual ℝ Plane).symm (D (D u) 0 (a⁻¹ • P w)))) ∧
      (S = B ∨ S = -B) ∧ ‖S - A‖ ≤ 5 * ε * (K / a) := by
  intro p P B
  have hε := (norm_nonneg _).trans hd
  have hK := (norm_nonneg _).trans hb
  obtain ⟨A,hA,hB⟩ := tube_shape_column hT ha he hi hu
  let N := e - i (gradient u 0)
  let n := normalize N
  let S := ‖N‖⁻¹ • ((svProj n).comp (A.comp (svProj n)))
  have hs : S = B ∨ S = -B := by
    rcases hB with h | h
    · exact Or.inl (ContinuousLinearMap.ext fun w => (h w).symm)
    · right
      apply ContinuousLinearMap.ext
      intro w
      rw [neg_apply,show B w = _ from h w,neg_neg]
      rfl
  have hl : 1 ≤ ‖N‖ := (tube_normal_direction hT ha he hi hu (mem_ball_self zero_lt_one)).1
  have hn : N ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hl)
  have hne : ‖N - e‖ ≤ ε := by
    rw [norm_sub_rev,show N = e - i (gradient u 0) from rfl,sub_sub_cancel,
      i.norm_map,gradient,LinearIsometryEquiv.norm_map]
    exact hd
  have ht : ‖n - e‖ ≤ 2 * ε := by
    have hnorm : ‖normalize N - N‖ ≤ ‖N - e‖ := by
      rw [norm_sub_rev]
      calc
        _ = ‖(‖N‖ - 1) • normalize N‖ := by rw [sub_smul,one_smul,norm_smul_normalize]
        _ = |‖N‖ - ‖e‖| := by rw [norm_smul,norm_normalize hn,mul_one,Real.norm_eq_abs,he]
        _ ≤ _ := abs_norm_sub_norm_le N e
    exact (norm_sub_le_norm_sub_add_norm_sub _ N _).trans (by linarith only [hnorm,hne])
  have hd' : ‖N‖ ≤ 1 + ε := by linarith only [norm_le_norm_sub_add N e,hne,he]
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,map_zero,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self]
  have hAe : A e = 0 := by simp only [hA,show i.toContinuousLinearMap.adjoint e = 0 from hPe,
                                         smul_zero,map_zero,neg_zero]
  have ho (w) : ⟪e,A w⟫ = 0 := by rw [hA]; exact (hi _).mpr ⟨_,map_neg _ _⟩
  have hbound : ‖A‖ ≤ K / a := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have hP : ‖P w‖ ≤ ‖w‖ := by
      simpa [P] using (white_projection_lipschitz i).dist_le_mul w 0
    rw [hA,norm_neg,i.norm_map,LinearIsometryEquiv.norm_map]
    refine ((D (D u) 0).le_of_opNorm_le hb _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),div_eq_mul_inv,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (by positivity)) hK
  refine ⟨A,S,hA,hs,?_⟩
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro w hw
  exact tube_shape_defect (norm_normalize hn) hw.le hε (by positivity)
    ⟨hl,hd'⟩ ht hbound hAe ho

end RemovableSingularityLean.OneSidedCurvature
