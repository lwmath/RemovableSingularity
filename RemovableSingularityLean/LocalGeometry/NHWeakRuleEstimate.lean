/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakTest
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import RemovableSingularityLean.LocalGeometry.GBMomentScale
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An Lᵖ majorant at the height scale

§2. Pass a pointwise sum of three Lᵖ terms and a constant
on the disk to a linear bound in the central height.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem nh_weak_rule_estimate {r C : ℝ} {p : ℝ≥0∞}
    (hr : 0 < r) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hC : 0 < C) :
    ∃ J : ℝ, 0 < J ∧ ∀ b : ℝ, 0 < b →
    ∀ (T F : E → ℝ) (G : E → E) (B : E → ℝ),
      let U := ball (0 : E) r
      let μ := volume.restrict U
      MemLp T p μ → MemLp F p μ → MemLp G p μ → MemLp B p μ →
      lpNorm F p μ ≤ C*b → lpNorm G p μ ≤ C → lpNorm B p μ ≤ C →
      (∀ x ∈ U, |T x| ≤ |F x| + C*b * (C * ‖G x‖ + |B x| + (2*C*C + C))) →
      lpNorm T p μ ≤ J*b := by
  let A := 2*C*C + C
  let M := (r ^ 2 * Real.pi) ^ p.toReal⁻¹
  have hA : 0 < A := by unfold A; positivity
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  refine ⟨C + C * (C*C + C + A*M),by positivity,?_⟩
  intro b hb T F G B U μ ht hf hg hd hf' hg' hd' hmaj
  let H := fun _ : E => A
  have hh : MemLp H p μ := jo_disk_memLp continuousOn_const p
  have hb₀ : lpNorm H p μ = A*M := by
    have hm : μ.real univ = r ^ 2 * Real.pi := by
      unfold μ U
      rw [Measure.real, Measure.restrict_apply_univ]
      exact graph_disk_area 0 hr
    unfold H
    rw [lpNorm_const' (zero_lt_one.trans_le hp).ne' hp', Real.norm_of_nonneg hA.le, hm]
  let X := (C • fun x => ‖G x‖) + (fun x => ‖B x‖)
  let Y := X + H
  let Z := (fun x => ‖F x‖) + (C*b) • Y
  have hX : MemLp X p μ := (hg.norm.const_smul C).add hd.norm
  have hY : MemLp Y p μ := hX.add hh
  have hZ : MemLp Z p μ := hf.norm.add (hY.const_smul (C*b))
  have hx : lpNorm X p μ ≤ C*C + C := by
    have h := lpNorm_add_le (g := fun x => ‖B x‖) (hg.norm.const_smul C) hp
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC.le,
      lpNorm_norm hg.aestronglyMeasurable, lpNorm_norm hd.aestronglyMeasurable] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hg' hC.le) hd')
  have hy : lpNorm Y p μ ≤ C*C + C + A*M :=
    (lpNorm_add_le (g := H) hX hp).trans (add_le_add hx hb₀.le)
  have he : ∀ᵐ x ∂μ, ‖T x‖ ≤ ‖Z x‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self (Z x))
    simpa only [X,Y,Z,H,A,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs] using hmaj x hx
  have hz : lpNorm T p μ ≤ lpNorm Z p μ :=
    ENNReal.toReal_mono hZ.eLpNorm_ne_top (eLpNorm_mono_ae ht.aestronglyMeasurable he)
  have h := lpNorm_add_le (g := (C*b) • Y) hf.norm hp
  rw [lpNorm_norm hf.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg (mul_pos hC hb).le] at h
  exact hz.trans (h.trans ((add_le_add hf'
    (mul_le_mul_of_nonneg_left hy (mul_pos hC hb).le)).trans (le_of_eq (by ring))))

end RemovableSingularityLean.LocalGeometry
