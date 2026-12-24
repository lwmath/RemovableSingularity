/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCutoff
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.Linarith

/-!
# An ambient annular cutoff at arbitrary scale

§4 and §6. Choose one cutoff on the unit
annulus. Rescaling its argument by the reciprocal radius keeps the
support away from both boundary spheres and divides the derivative
bound by the radius.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric

theorem mass_annulus_cutoff :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 0 < R → ∃ w : E3 → ℝ,
      ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
      tsupport w ⊆ {x : E3 | R / 4 < ‖x‖ ∧ ‖x‖ < 4 * R} ∧
      (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x : E3, x ∈ {y : E3 | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 * R} → w x = 1) ∧
      ∀ x, ‖fderiv ℝ w x‖ ≤ L / R := by
  let K := {x : E3 | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3}
  let U := {x : E3 | 1 / 4 < ‖x‖ ∧ ‖x‖ < 4}
  have hk : IsCompact K := by
    refine (isCompact_closedBall (0 : E3) 3).of_isClosed_subset ?_ fun _ hx =>
      mem_closedBall_zero_iff.mpr hx.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsub : K ⊆ U := fun _ hx =>
    ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  obtain ⟨w, L, hw, hc, ht, hv, hone, hL, hd⟩ := mass_cutoff hk ho hsub
  refine ⟨L, hL, ?_⟩
  intro R hR
  have hdil : ContDiff ℝ 1 (fun x : E3 => R⁻¹ • x) := contDiff_id.const_smul _
  have hn (x : E3) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm]
  refine ⟨fun x => w (R⁻¹ • x), hw.comp hdil, hc.comp_smul (inv_ne_zero hR.ne'),
    ?_, fun _ => hv _, ?_, ?_⟩
  · intro x hx
    have hu : 1 / 4 < ‖R⁻¹ • x‖ ∧ ‖R⁻¹ • x‖ < 4 :=
      ht (tsupport_comp_subset_preimage w hdil.continuous hx)
    rw [hn, lt_div_iff₀ hR, div_lt_iff₀ hR] at hu
    exact ⟨by linarith only [hu.1], hu.2⟩
  · intro x hx
    apply hone
    change 1 / 2 ≤ ‖R⁻¹ • x‖ ∧ ‖R⁻¹ • x‖ ≤ 3
    rw [hn, le_div_iff₀ hR, div_le_iff₀ hR]
    exact ⟨by linarith only [hx.1], hx.2⟩
  · intro x
    rw [fderiv_comp_smul]
    refine (norm_smul_le R⁻¹ (fderiv ℝ w (R⁻¹ • x))).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hd _) (inv_nonneg.mpr hR.le)

end RemovableSingularityLean.OneSidedCurvature
