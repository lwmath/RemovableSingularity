/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-!
# Radial comparison profiles

§2. Write the profile in terms of squared distance so both
derivatives can be computed without differentiating a square root.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

@[expose] noncomputable def dtProfile (p : E) (m c b : ℝ) (y : E) :=
  c * (‖y-p‖ ^ 2) ^ (-m) - b

theorem dt_profile_smooth {p y : E} (m c b : ℝ) (hy : y ≠ p) :
    ContDiffAt ℝ 2 (dtProfile p m c b) y := by
  have h : ContDiffAt ℝ 2 (fun z : E => ‖z-p‖ ^ 2) y :=
    ContDiffAt.norm_sq (𝕜 := ℝ) (contDiffAt_id.sub contDiffAt_const)
  exact (contDiffAt_const.mul (h.rpow_const_of_ne
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))))).sub contDiffAt_const

private theorem dt_squared {p y : E} :
    HasFDerivAt (fun z => ‖z-p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y-p)) y := by
  simpa only [ContinuousLinearMap.comp_id, two_smul, id_eq] using!
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const p).norm_sq

theorem dt_profile_first {p y : E} (m c b : ℝ) (hy : y ≠ p) (v : E) :
    D (dtProfile p m c b) y v = -2*m*c * (‖y-p‖ ^ 2) ^ (-m-1) * ⟪y-p, v⟫ := by
  have h : ‖y-p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  rw [show D (dtProfile p m c b) y = _ from
    ((((dt_squared (y := y) (p := p)).rpow_const (p := -m) (Or.inl h)).const_mul c).sub_const b).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

theorem dt_profile_second {p y : E} (m c b : ℝ) (hy : y ≠ p) (v w : E) :
    let s := ‖y-p‖ ^ 2
    let T := c * s ^ (-m-1)
    D (D (dtProfile p m c b)) y v w =
      4*m*(m+1)*T/s * ⟪y-p, v⟫ * ⟪y-p, w⟫ - 2*m*T * ⟪v, w⟫ := by
  have h : ‖y-p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  have hd := (((dt_profile_smooth m c b hy).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w y)
  have he : (fun z => D (dtProfile p m c b) z w) =ᶠ[𝓝 y]
      fun z => -2*m*c * (‖z-p‖ ^ 2) ^ (-m-1) * ⟪z-p, w⟫ := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz using dt_profile_first m c b hz w
  have hu := (((dt_squared (y := y) (p := p)).rpow_const
    (p := -m-1) (Or.inl h)).const_mul (-2*m*c)).mul
      (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const p).inner ℝ (hasFDerivAt_const w y))
  have hh := DFunLike.congr_fun (hd.unique (hu.congr_of_eventuallyEq he)) v
  simp [fderivInnerCLM_apply, Real.rpow_sub_one h (-m-1)] at hh
  dsimp only
  rw [hh]
  simp only [inner_sub_left]
  ring

end RemovableSingularityLean.LocalGeometry
