/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleArea
public import RemovableSingularityLean.Weights.BandMomentDC
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The physical tensor field on the rescaled window

§7. Keep the area normalization of the interface flux
separate from the scaled quadratic density. The two estimates use
the same comparison between the polar and curvature radii.
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open scoped RealInnerProductSpace ContDiff ENNReal

local notation "μ" => surfaceMeasure E3
local notation "Ω" => (Set.preimage (fun z : E3 => ‖z‖) (Ioo (1/64:ℝ) (1/4)))

variable {S : Set E3} {R : ℝ} {I : Set E3} {F : E3 → E3 → ℝ} {Y₀ : E3 → E3}
local notation "X" => (fun y : E3 => R • y)
local notation "V" => (Set.preimage X S ⊓ Ω)

private theorem band_curl_scale_factor {s A r d C K R : ℝ} {v n H : ℝ}
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hr : 0 < r)
    (hK : 0 ≤ K) (hR : 0 < R) (hv : 0 ≤ v) (hv' : d * v ≤ C) (hn : n ≤ K*v)
    (hH : 0 ≤ H) (hH' : d^2 * H ≤ K*C^2) (hb : s ≤ A*(r/R)*d) :
    s * (R/r * v) ≤ A*C ∧ s * (R/r * n) ≤ K*(A*C) ∧
    s^2 * ((R/r)^2 * H) ≤ K*(A*C)^2 := by
  have ht : s * (R/r) ≤ A*d :=
    (mul_le_mul_of_nonneg_right hb (div_nonneg hR.le hr.le)).trans_eq (by field_simp)
  have ha : s * (R/r * v) ≤ A*C := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht hv).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv' hA)
  refine ⟨ha,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn
      (div_nonneg hR.le hr.le)) hs).trans ?_
    rw [mul_left_comm (R/r) K,mul_left_comm s K]
    exact mul_le_mul_of_nonneg_left ha hK
  rw [← mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) hH).trans ?_
  rw [mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hH' (sq_nonneg A)).trans_eq (by ring)

theorem band_curl_scale_flux (hs : embedded_surface S) (hR : 0 < R)
    (hv : embedded_surface V)
    (hh : ∀ x z (t : ℝ), F x (t • z) = |t| * F x z)
    (hP : ContinuousOn (fun x => joP F (x,gapBaseNormal S x x)) S)
    {C K : ℝ} (hK : 0 ≤ K) {square mass : E3 → ℝ} :
    let d := relativeCurvatureRadius S
    let W := fun x => svProj (gapBaseNormal S x x) (Y₀ x)
    let L := fun x => ‖x‖⁻¹ • W x
    ContinuousOn L I →
    (∀ x ∈ I, let P := joP F (x,gapBaseNormal S x x)
      0 ≤ d x ∧ ‖P‖ ≤ K ∧ d x * ‖W x‖ ≤ C ∧ d x^2 * square x ≤ K*C^2 ∧
      P (W x) (W x) ≤ square x ∧ 0 ≤ square x ∧ 0 ≤ mass x ∧ mass x ≤ 1) →
    let D := V ∩ X ⁻¹' I
    let J := fun y : E3 => F ((0:E3) + R • y)
    let Y := fun y : E3 => R • L (R • y)
    let P := fun y => joP J (y,gapBaseNormal V y y)
    let A := fun y : E3 => (R/‖R • y‖)^2 * square (R • y)
    let Z := fun y => svAreaFactor • fluxIntrinsicTensor J V y (Y y)
    ContinuousOn Y D ∧ ContinuousOn Z D ∧
    ∀ y ∈ D, let x := R • y
      P y (Y y) (Y y) ≤ A y ∧ 0 ≤ A y ∧ 0 ≤ mass x ∧ mass x ≤ 1 ∧
      ∀ s B : ℝ, 0 ≤ s → 0 ≤ B → s ≤ B*(‖x‖/R)*d x →
        s * ‖Y y‖ ≤ B*C ∧ s * ‖Z y‖ ≤ svAreaFactor * (K*(B*C)) ∧
          s^2 * A y ≤ K*(B*C)^2 := by
  intro d W L hL hsize D J Y P A Z
  have hc : ContinuousOn X D := (continuous_id.const_smul R).continuousOn
  have hY : ContinuousOn Y D := (hL.comp hc (fun _ h => h.2)).const_smul R
  have he (y) (hy : y ∈ D) : P y = joP F (R • y,gapBaseNormal S (R • y) (R • y)) :=
    ((band_curl_scale_gradient hs hR hv hy.1).2.2 F (hh _)).1
  have hP' : ContinuousOn P D :=
    (hP.comp hc (fun _ h => h.1.1)).congr (fun _ hy => he _ hy)
  have hZ : ContinuousOn Z D :=
    ((toDual ℝ E3).symm.continuous.comp_continuousOn (hP'.clm_apply hY)).const_smul svAreaFactor
  refine ⟨hY,hZ,?_⟩
  intro y hy x
  obtain ⟨_,hk,hv',hH,hYY,h₀,hm⟩ := hsize x hy.2
  have hr : 0 < ‖x‖ := by
    unfold x
    rw [norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_pos hR (lt_trans (by norm_num : (0:ℝ) < 1/64) hy.1.2.1)
  have hq : Y y = (R/‖x‖) • W x := by unfold Y L x; rw [smul_smul,div_eq_mul_inv]
  have hP₀ : ‖P y‖ ≤ K := (congrArg norm (he y hy)).trans_le hk
  refine ⟨?_,mul_nonneg (sq_nonneg _) h₀,hm.1,hm.2,?_⟩
  · rw [hq,he y hy,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left hYY (sq_nonneg _)
  intro s B hs' hB hb
  obtain ⟨h₁,h₂,h₃⟩ := band_curl_scale_factor hs' hB hr hK hR
    (norm_nonneg _) hv' ((P y).le_of_opNorm_le hP₀ (W x)) h₀ hH hb
  have ha : 0 ≤ R / ‖x‖ := div_nonneg hR.le hr.le
  refine ⟨by rw [hq,norm_smul,Real.norm_of_nonneg ha]; exact h₁,?_,h₃⟩
  change s * ‖svAreaFactor • (toDual ℝ E3).symm (P y (Y y))‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg svAreaFactor_pos.le,LinearIsometryEquiv.norm_map,
    hq,map_smul,norm_smul,Real.norm_of_nonneg ha,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ svAreaFactor_pos.le

end RemovableSingularityLean.Weights
