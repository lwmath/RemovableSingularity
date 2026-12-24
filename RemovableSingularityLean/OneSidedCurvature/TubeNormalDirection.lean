/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
public import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-!
# The unit normal used when recentering a lift

§6. Differentiate a defining equation along the
physical graph. The selected normal is a nonzero multiple of
the graph normal, with no choice of sign across the surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set InnerProductSpace LocalGeometry Filter Topology RemovalCriteria NormedSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_normal_direction {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u)
    {x : Plane} (hx : x ∈ ball 0 1) :
    let q := c + a • (i x + u x • e)
    let N := e - i (gradient u x)
    1 ≤ ‖N‖ ∧ ‖N‖ ≤ 3 ∧
      (normalize N = gapBaseNormal T q q ∨ normalize N = -gapBaseNormal T q q) := by
  intro q N
  have hn : 1 ≤ ‖N‖ := by
    have H := abs_real_inner_le_norm e N
    unfold N at H
    rwa [inner_sub_right,(hi _).mpr ⟨_,rfl⟩,real_inner_self_eq_norm_sq,he,
      one_pow,sub_zero,abs_one,one_mul] at H
  have hb : ‖N‖ ≤ 3 := by
    refine (norm_sub_le e _).trans ?_
    rw [he,i.norm_map,gradient,LinearIsometryEquiv.norm_map]
    linarith only [hu.2.1 x hx]
  refine ⟨hn,hb,?_⟩
  let g := fun z => c + a • (i z + u z • e)
  let n := gapBaseNormal T q q
  have hq : q ∈ T := (hu.2.2 x hx).1
  have hunit : ‖n‖ = 1 := norm_gapBaseNormal hT hq
  have hd := ((i.toContinuousLinearMap.hasFDerivAt.add
    (((hu.1 x hx).differentiableAt (by decide)).hasFDerivAt.smul_const e)).const_smul a).const_add c
  have horth (p : Plane) : ⟪n,i p⟫ + fderiv ℝ u x p * ⟪n,e⟫ = 0 := by
    obtain ⟨f,hf,hf'⟩ := exists_tangent_equation hT hq
    have hfc : ContDiffAt ℝ 2 f q := contMDiffAt_iff_contDiffAt.mp hf.1
    have hz : (f ∘ g) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hx,hd.continuousAt.eventually hf.2.2] with z hz h
      exact h.mp (hu.2.2 z hz).1
    have hzero := ((hfc.differentiableAt (by decide)).hasFDerivAt.comp x hd).unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq hz)
    have hker : fderiv ℝ f q (a • (i p + fderiv ℝ u x p • e)) = 0 :=
      DFunLike.congr_fun hzero p
    have ho := ((gap_local_normal_eventually hf).self_of_nhds.2.2.2 _).mp hker
    rw [← hf'] at ho
    change ⟪n,a • (i p + fderiv ℝ u x p • e)⟫ = 0 at ho
    rw [real_inner_smul_right,inner_add_right,real_inner_smul_right] at ho
    exact (mul_eq_zero.mp ho).resolve_left ha.ne'
  have hP : i.toContinuousLinearMap.adjoint n = (-⟪n,e⟫) • gradient u x := by
    apply ext_inner_right ℝ
    intro p
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,inner_gradient_left]
    change ⟪n,i p⟫ = _
    linarith only [horth p]
  have heq : n = ⟪n,e⟫ • N := by
    have hh := white_projection_split he hi n
    rw [hP,map_smul,neg_smul,real_inner_comm n e] at hh
    unfold N
    rw [smul_sub,sub_eq_add_neg,hh,add_sub_cancel]
  have hnormalize := (normalize_eq_self_of_norm_eq_one hunit).symm.trans (congrArg NormedSpace.normalize heq)
  rcases lt_trichotomy ⟪n,e⟫ 0 with h|h|h
  · rw [normalize_smul_of_neg h] at hnormalize
    exact Or.inr (by rw [show gapBaseNormal T q q = -normalize N from hnormalize,neg_neg])
  · rw [h,zero_smul] at heq
    exact False.elim ((norm_pos_iff.mp (zero_lt_one.trans_eq hunit.symm)) heq)
  · rw [normalize_smul_of_pos h] at hnormalize
    exact Or.inl hnormalize.symm

end RemovableSingularityLean.OneSidedCurvature
