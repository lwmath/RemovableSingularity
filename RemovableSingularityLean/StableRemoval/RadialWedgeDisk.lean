/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWeakWedge
public import RemovableSingularityLean.OneSidedCurvature.TubeCrossIdentity
import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.Ring

/-!
# Alternating densities in a surface chart

§7. An oriented orthonormal frame gives the same
two-form as any positive parametrization, with the area factor.
The corresponding compactly supported planar integral vanishes.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
open MeasureTheory
local notation "D" => fderiv ℝ
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : Plane)

theorem radial_wedge_frame {n e X Y : E3} {J : ℝ} (hn : ‖n‖ = 1)
    (he : ‖e‖ = 1) (ht : ⟪n,e⟫ = 0) (hX : ⟪n,X⟫ = 0) (hY : ⟪n,Y⟫ = 0)
    (hc : tubeCross X Y = J • n) (L : E3 →L[ℝ] Cov) (A : E3 →L[ℝ] E3) :
    let v := tubeCross n e
    L X (A Y) - L Y (A X) = J * (L e (A v) - L v (A e)) := by
  intro v
  obtain ⟨ho,hu⟩ := flux_oriented_frame hn he ht
  have hex (w) (hw : ⟪n,w⟫ = 0) : w = ⟪e,w⟫ • e + ⟪v,w⟫ • v := by
    have h := jo_dual_expand hn hu hu (orthonormal_iff_ite.mp ho) w
    rw [Fin.sum_univ_two,hw,zero_smul,sub_zero] at h
    exact h.symm
  have hJ : ⟪e,X⟫ * ⟪v,Y⟫ - ⟪e,Y⟫ * ⟪v,X⟫ = J := by
    rw [← tube_cross_pair,hc]
    unfold v
    rw [tubeCross_cross,real_inner_self_eq_norm_sq,he,one_pow,one_smul,
      real_inner_comm n e,ht,zero_smul,sub_zero,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  rw [hex X hX,hex Y hY,← hJ]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

theorem radial_wedge_disk {R : ℝ} {H : Plane → Cov} {G : Plane → E3} {ψ : Plane → ℝ}
    (hH : ∀ x ∈ Ω R, ContDiffAt ℝ 1 H x) (hG : ∀ x ∈ Ω R, ContDiffAt ℝ 1 G x)
    (hψ : ContDiff ℝ 1 ψ) (hk : HasCompactSupport ψ) (ht : tsupport ψ ⊆ Ω R) :
    let W := fun x => ψ x * (D H x (b 0) (D G x (b 1)) - D H x (b 1) (D G x (b 0))) +
      (D ψ x (b 0) * H x (D G x (b 1)) - D ψ x (b 1) * H x (D G x (b 0)))
    IntegrableOn W (Ω R) ∧ (∫ x in Ω R, W x) = 0 := by
  intro W
  by_cases hr : 0 < R
  · obtain ⟨r,⟨hr',hrR⟩,ht'⟩ := exists_pos_lt_subset_ball hr (isClosed_tsupport _) ht
    let V := fun x => ψ x * (D H x (b 0) (D G x (b 1)) - D H x (b 1) (D G x (b 0)))
    let T := fun x => D ψ x (b 0) * H x (D G x (b 1)) - D ψ x (b 1) * H x (D G x (b 0))
    let K := closedBall (0 : Plane) r
    have hsub : K ⊆ Ω R := closedBall_subset_ball hrR
    have h₀ : ContinuousOn H K := fun _ hx => (hH _ (hsub hx)).continuousAt.continuousWithinAt
    have h₁ (i) : ContinuousOn (fun x => D H x (b i)) K := fun _ hx =>
      (((hH _ (hsub hx)).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    have h₂ (i) : ContinuousOn (fun x => D G x (b i)) K := fun _ hx =>
      (((hG _ (hsub hx)).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt
    have h₃ (i) : ContinuousOn (fun x => D ψ x (b i)) K :=
      ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have hV : ContinuousOn V K :=
      hψ.continuous.continuousOn.mul (((h₁ 0).clm_apply (h₂ 1)).sub ((h₁ 1).clm_apply (h₂ 0)))
    have hT : ContinuousOn T K :=
      ((h₃ 0).mul (h₀.clm_apply (h₂ 1))).sub ((h₃ 1).mul (h₀.clm_apply (h₂ 0)))
    have hiV : IntegrableOn V (Ω r) := (hV.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hiT : IntegrableOn T (Ω r) := (hT.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hz (y) (hy : y ∉ Ω r) : W y = 0 := by
      have hm := mt (@ht' y) hy
      have hd : D ψ y = 0 := fderiv_of_notMem_tsupport ℝ hm
      simp [W,image_eq_zero_of_notMem_tsupport hm,hd]
    have hi : IntegrableOn W (Ω r) := hiV.add hiT
    refine ⟨(hi.integrable_of_forall_notMem_eq_zero hz).integrableOn,?_⟩
    have htR : Ω r ⊆ Ω R := ball_subset_ball hrR.le
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => hz y (mt (@htR y) hy)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    change (∫ y in Ω r, V y + T y) = 0
    rw [integral_add hiV hiT]
    exact eq_neg_iff_add_eq_zero.mp (flux_weak_wedge hr' hrR hH hG hψ hk ht')
  rw [ball_eq_empty.mpr (le_of_not_gt hr)]
  exact ⟨integrableOn_empty,setIntegral_empty⟩

end RemovableSingularityLean.StableRemoval
