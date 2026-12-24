/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTiltDerivative
public import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing the differential with the projected shape difference

§4. First subtract the shape difference projected onto
the reference plane. Replacing that projection by the actual tangent
projection costs at most four times the tilt times the shape defect.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry
open scoped RealInnerProductSpace

private theorem tube_iso_proj {n N : E3} {f : ℝ} (hn : ‖n‖ = 1) (hN : ‖N‖ = 1)
    (hc : ‖n - N‖ ≤ 2 * f) (u : E3) : ‖svProj N u - svProj n u‖ ≤ 4 * f * ‖u‖ := by
  have he : svProj N u - svProj n u = ⟪n,u⟫ • (n - N) + ⟪n - N,u⟫ • N := by
    change (u - ⟪N,u⟫ • N) - (u - ⟪n,u⟫ • n) = _
    rw [smul_sub,inner_sub_left,sub_smul]
    abel
  have h := abs_real_inner_le_norm n u
  rw [hn,one_mul] at h
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hN,mul_one]
  refine (add_le_add (mul_le_mul h hc (norm_nonneg _) (norm_nonneg _))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))).trans_eq ?_
  ring

theorem tube_iso_error {n N : E3} {A H Q : E3 →L[ℝ] E3} {M d f : ℝ}
    (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (hc : ‖n - N‖ ≤ 2 * f)
    (hH : ‖H‖ ≤ M) (ho : ∀ u, ⟪N,H u⟫ = 0)
    (hd : ‖A - H.comp (svProj N)‖ ≤ d)
    (hq : ∀ z, ⟪n,z⟫ = 0 → Q z = svProj N (A z) -
      (⟪H z,n⟫ • N + ⟪N,n⟫ • H z)) :
    let R := H.comp (svProj N)
    let T := ((svProj n).comp (A - R)).comp (svProj n)
    ‖Q.comp (svProj n) - T‖ ≤ (6 * M + 4) * f * (1 + d) := by
  intro R T
  have hM := (norm_nonneg _).trans hH
  have hd' := (norm_nonneg _).trans hd
  have hf : 0 ≤ f := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hc) zero_lt_two
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  let z := svProj n u
  have hz : ⟪n,z⟫ = 0 := tube_proj_tangent hn _
  have h₁ : ‖Q z - svProj N ((A - R) z)‖ ≤ 6 * M * f * ‖z‖ := by
    have h := tube_tilt_error (A := R) (d := 0) hN hz hH ho hc
      (by change ‖R - R‖ ≤ 0; rw [sub_self,norm_zero])
    rw [zero_add] at h
    rw [hq z hz,sub_apply,map_sub,sub_sub_sub_cancel_left]
    exact h
  have h₂ : ‖svProj N ((A - R) z) - svProj n ((A - R) z)‖ ≤
      4 * f * (d * ‖z‖) := (tube_iso_proj hn hN hc _).trans
    (mul_le_mul_of_nonneg_left ((A - R).le_of_opNorm_le hd z) (by positivity))
  change ‖Q z - svProj n ((A - R) z)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (svProj N ((A - R) z)) _).trans
    ((add_le_add h₁ h₂).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tube_proj_le hn u) (by positivity))
  change _ ≤ (6 * M + 4) * f * (1 + d) * ‖z‖
  linarith only [show 0 ≤ M * f * d * ‖z‖ by positivity,show 0 ≤ f * ‖z‖ by positivity]

end RemovableSingularityLean.OneSidedCurvature
