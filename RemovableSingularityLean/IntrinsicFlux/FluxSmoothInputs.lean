/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSmoothCovector
public import RemovableSingularityLean.IntrinsicFlux.FluxLFrameMean
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.NormNum

/-!
# Smooth tangential approximations to the two covectors

§5. Smooth in the ambient variables first and project
onto the tangent plane without increasing the error. The approximation
to L still needs to have its circle mean subtracted.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

local notation "Cov" => E3 →L[ℝ] ℝ

private theorem flux_project_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {T : Set X} (hk : IsCompact T) {N : X → E3}
    (hN : ContDiff ℝ ∞ N) (hn : ∀ p ∈ T, ‖N p‖ = 1) {f : X → Cov}
    (hf : ContinuousOn f T) (ht : ∀ p ∈ T, f p (N p) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Cov, ContDiff ℝ ∞ g ∧ ∀ p ∈ T, g p (N p) = 0 ∧ ‖g p - f p‖ ≤ ε := by
  obtain ⟨g,hg,hclose⟩ := flux_smooth_covector hk hf hε
  have hP : ContDiff ℝ ∞ (fun p => svProj (N p)) :=
    contDiff_const.sub (((innerSL ℝ (E := E3)).contDiff.comp hN).smulRight hN)
  refine ⟨fun p => (g p).comp (svProj (N p)),hg.clm_comp hP,?_⟩
  intro p hp
  constructor
  · have hz : svProj (N p) (N p) = 0 := by
      change N p - ⟪N p,N p⟫ • N p = 0
      rw [real_inner_self_eq_norm_sq,hn p hp,one_pow,one_smul,sub_self]
    rw [ContinuousLinearMap.comp_apply,hz,map_zero]
  · refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w => ?_
    have he : f p (svProj (N p) w) = f p w := by
      change f p (w - ⟪N p,w⟫ • N p) = _
      rw [map_sub,map_smul,ht p hp,smul_zero,sub_zero]
    rw [sub_apply,ContinuousLinearMap.comp_apply,← he]
    exact ((g p - f p).le_of_opNorm_le (hclose p hp) _).trans
      (mul_le_mul_of_nonneg_left (tube_proj_le (hn p hp) w) hε.le)

theorem flux_smooth_inputs {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∀ ε : ℝ, 0 < ε → ∃ A : Data → Cov, ∃ B : E3 × E3 → Cov,
      ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      (∀ p ∈ fluxFrames, A p p.1.2 = 0 ∧
        ‖A p - (fluxLFrame F p).toContinuousLinearMap‖ ≤ ε) ∧
      ∀ p ∈ K ×ˢ sphere (0 : E3) 1, B p p.2 = 0 ∧
        ‖B p - (fluxBetaSphere F p).toContinuousLinearMap‖ ≤ ε := by
  intro ε hε
  obtain ⟨A,hA,hA'⟩ := flux_project_smooth flux_frames_compact
    (N := fun p => p.1.2) contDiff_fst.snd (fun _ hp => mem_sphere_zero_iff_norm.mp hp.1.1.1.2)
    (flux_L_continuous hl hf hell) (fun _ hp => flux_L_radial F hp) hε
  have ht : ∀ p ∈ K ×ˢ sphere (0 : E3) 1, fluxBetaSphere F p p.2 = 0 := by
    rintro ⟨x,n⟩ ⟨hx,hn⟩
    have hu : x ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
    have hn' := mem_sphere_zero_iff_norm.mp hn
    exact flux_beta_radial hn' (hf x hu n (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero)))
      (hh x hu)
  obtain ⟨B,hB,hB'⟩ := flux_project_smooth (T := K ×ˢ sphere (0 : E3) 1)
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)) contDiff_snd
    (fun _ hp => mem_sphere_zero_iff_norm.mp hp.2)
    (flux_beta_continuous hl hf hell) ht hε
  exact ⟨A,B,hA,hB,hA',hB'⟩

end RemovableSingularityLean.IntrinsicFlux
