/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHBound
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the reciprocal transverse factor

§2. Only one derivative of the moving normal and the
target gradient occurs in the transverse factor.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem nh_reciprocal {X : E → ℝ} {x : E} (hc : ContDiffAt ℝ 1 X x)
    (hp : 1/2 ≤ X x) :
    ContDiffAt ℝ 1 (fun z => (X z)⁻¹) x ∧ ‖(X x)⁻¹‖ ≤ 2 ∧
    ‖D (fun z => (X z)⁻¹) x‖ ≤ 4 * ‖D X x‖ := by
  let f := fun z => (X z)⁻¹
  have hx : 0 < X x := by linarith
  have hf : ContDiffAt ℝ 1 f x := hc.inv hx.ne'
  have hb : ‖f x‖ ≤ 2 := by
    unfold f
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_le_iff_one_le_mul₀ hx]
    linarith
  refine ⟨hf,hb,?_⟩
  have he : f * X =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hc.continuousAt.eventually_ne hx.ne'] with z hz using inv_mul_cancel₀ hz
  have hd := ((hf.differentiableAt one_ne_zero).hasFDerivAt.mul
    (hc.differentiableAt one_ne_zero).hasFDerivAt).unique
      ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq he)
  have heq : X x • D f x = -(f x • D X x) := eq_neg_of_add_eq_zero_right hd
  have hh := congrArg norm heq
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hx.le] at hh
  change ‖D f x‖ ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_right hb (norm_nonneg (D X x)),
    mul_le_mul_of_nonneg_right hp (norm_nonneg (D f x))]

theorem nh_inverse_factor {P : E → Dual} {N : E → E} {a : E → ℝ} {x : E} {H M : ℝ}
    (hP : ContDiffAt ℝ 1 P x) (hN : ContDiffAt ℝ 1 N x) (ha : ContDiffAt ℝ 1 a x)
    (hp : ‖P x‖ ≤ 1) (hn : ‖N x‖ ≤ 1) (hdp : ‖D P x‖ ≤ M)
    (hdn : ‖D N x‖ ≤ H) (hda : ‖D a x‖ ≤ H) (hmin : 1/2 ≤ a x - P x (N x)) :
    let k := fun z => (a z - P z (N z))⁻¹
    ContDiffAt ℝ 1 k x ∧ ‖k x‖ ≤ 2 ∧ ‖D k x‖ ≤ 4 * (H + (H+M)) := by
  intro k
  obtain ⟨hc,hk,hd⟩ := nh_reciprocal (ha.sub (hP.clm_apply hN)) hmin
  refine ⟨hc,hk,hd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [((ha.differentiableAt one_ne_zero).hasFDerivAt.fun_sub
    ((hP.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hN.differentiableAt one_ne_zero).hasFDerivAt)).fderiv]
  refine (norm_sub_le ..).trans (add_le_add hda ((norm_add_le ..).trans (add_le_add ?_ ?_)))
  · exact ((P x).opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hdn)
  · exact ((D P x).flip.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans
      (by simpa using hdp))

end RemovableSingularityLean.LocalGeometry
