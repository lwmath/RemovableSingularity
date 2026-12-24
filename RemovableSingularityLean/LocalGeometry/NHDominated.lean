/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakTest
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Converting the two Hessian bounds into a weak derivative estimate

§2. The dominating functions are the target Hessian shift,
one entry of the vertical gap Hessian, and a constant of order b.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem nh_dominated {F : Type*} [NormedAddCommGroup F] {r C K : ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hC : 0 < C) (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {f : E → ℝ} {G : E → F} {B : E → ℝ} {b : ℝ},
      let V := ball (0 : E) r
      let μ := volume.restrict V
      0 < b → ContinuousOn f (closedBall 0 r) →
      MemLp G q μ → MemLp B q μ → lpNorm G q μ ≤ C*b → lpNorm B q μ ≤ C*b →
      (∀ x ∈ V, ‖f x‖ ≤ 2*(‖G x‖ + |B x|) + K*b) →
      lpNorm f q μ ≤ M*b := by
  let V := ball (0 : E) r
  let μ := volume.restrict V
  let o := fun _ : E => (1 : ℝ)
  have ho : MemLp o q μ := jo_disk_memLp continuousOn_const q
  have ho' : 0 ≤ lpNorm o q μ := lpNorm_nonneg
  refine ⟨4*C + K*lpNorm o q μ,by positivity,?_⟩
  intro f G B b _ _ hb hf hG hB hG' hB' hdom
  let g := fun x => ‖G x‖
  let a := fun x => ‖B x‖
  let w := (2 : ℝ) • (g+a) + (K*b) • o
  have hm := (hG.norm.add hB.norm).const_smul (2 : ℝ)
  have hw : MemLp w q μ := hm.add (ho.const_smul _)
  have he : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖w x‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := V) measurableSet_ball] with x hx
    refine (hdom x hx).trans ?_
    simp only [w,g,a,o,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,mul_one]
    exact le_abs_self _
  have h₁ : lpNorm f q μ ≤ lpNorm w q μ := ENNReal.toReal_mono hw.eLpNorm_ne_top
    (eLpNorm_mono_ae (jo_disk_memLp hf q).aestronglyMeasurable he)
  have h₂ := lpNorm_add_le (g := a) (show MemLp g q μ from hG.norm) hq
  have h₃ := lpNorm_add_le (g := (K*b) • o) hm hq
  unfold g a at h₂
  rw [lpNorm_norm hG.aestronglyMeasurable,lpNorm_norm hB.aestronglyMeasurable] at h₂
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by positivity : 0 ≤ K*b)] at h₃
  refine h₁.trans (h₃.trans ?_)
  linarith only [h₂,hG',hB']

end RemovableSingularityLean.LocalGeometry
