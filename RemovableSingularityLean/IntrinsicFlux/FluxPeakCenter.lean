/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteHessian
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature at the center of a horizontal graph

§5. Dilate both the graph and its parameter plane to
set the center curvature equal to one. The second derivative then
scales by the reciprocal of the original curvature.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
local notation "G" => (fun x : Plane => i x + u x • n)
local notation "P" => i.toContinuousLinearMap.adjoint

/-- Bound the center curvature by the Hessian without fixing the curvature scale. -/
theorem flux_peak_center (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u 0) (h0 : u 0 = 0) (hd : fderiv ℝ u 0 = 0)
    (hg : ∀ᶠ x in 𝓝 0, G x ∈ S ∧ P (G x) = x)
    (hinv : ∀ᶠ y in 𝓝 (0 : E3), y ∈ S → G (P y) = y) :
    gapBaseCurvature S 0 ≤ 2 * ‖fderiv ℝ (fderiv ℝ u) 0‖ := by
  rcases le_or_gt (gapBaseCurvature S 0) 0 with hk | hk
  · exact hk.trans (by positivity)
  let r := (gapBaseCurvature S 0)⁻¹
  have hr : 0 < r := inv_pos.mpr hk
  let T := (fun z : E3 => r • z) ⁻¹' S
  let a := fun z : Plane => r⁻¹ • u (r • z)
  let X := fun z => i z + a z • n
  have hS0 : (0 : E3) ∈ S := by simpa [h0] using hg.self_of_nhds.1
  have hT : embedded_surface T := by
    simpa only [zero_add] using (embedded_surface_dilation (p := 0) hr hs)
  have h1 : gapBaseCurvature T 0 = 1 := by
    have H := gapBaseCurvature_dilation (p := 0) (x := 0) hr hs
      (by simpa only [smul_zero, zero_add] using hS0)
    simpa only [r, zero_add, smul_zero, inv_mul_cancel₀ hk.ne'] using H
  have hc : ContDiffAt ℝ 2 a 0 := by
    have h : ContDiffAt ℝ 2 u (r • (0 : Plane)) := by rwa [smul_zero]
    exact (h.comp (f := fun z => r • z) 0 (contDiffAt_id.const_smul r)).const_smul _
  have ha0 : a 0 = 0 := by simp [a, h0]
  have hD : fderiv ℝ a = fun z => fderiv ℝ u (r • z) := by
    change fderiv ℝ (r⁻¹ • fun z => u (r • z)) = _
    rw [fderiv_const_smul_field]
    funext z
    rw [Pi.smul_apply, fderiv_comp_smul, inv_smul_smul₀ hr.ne']
  have hd0 : fderiv ℝ a 0 = 0 := by simp only [hD, smul_zero, hd]
  have hX (z : Plane) : r • X z = G (r • z) := by
    change r • (i z + a z • n) = i (r • z) + u (r • z) • n
    rw [smul_add, map_smul, ← smul_assoc,
      show r • a z = u (r • z) from smul_inv_smul₀ hr.ne' _]
  have ht : Tendsto (fun z : Plane => r • z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      (show Continuous (fun z : Plane => r • z) from continuous_id.const_smul r).tendsto 0
  have ht' : Tendsto (fun z : E3 => r • z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      (show Continuous (fun z : E3 => r • z) from continuous_id.const_smul r).tendsto 0
  have hg' : ∀ᶠ z in 𝓝 0, X z ∈ T ∧ P (X z) = z := by
    filter_upwards [ht.eventually hg] with z hz
    refine ⟨?_, ?_⟩
    · change r • X z ∈ S
      rw [hX]
      exact hz.1
    · apply smul_right_injective Plane hr.ne'
      change r • P (X z) = r • z
      rw [← map_smul, hX]
      exact hz.2
  have hinv' : ∀ᶠ z in 𝓝 (0 : E3), z ∈ T → X (P z) = z := by
    filter_upwards [ht'.eventually hinv] with z hz hmem
    apply smul_right_injective E3 hr.ne'
    change r • X (P z) = r • z
    rw [hX, ← map_smul]
    exact hz hmem
  obtain ⟨v, w, hv, hw, hh⟩ :=
    white_hessian_center_strong hT hn hi hc ha0 hd0 hg' hinv' h1
  rw [hD, fderiv_comp_smul, smul_zero, smul_apply, smul_apply, smul_eq_mul,
    abs_mul, abs_of_pos hr] at hh
  let H := fderiv ℝ (fderiv ℝ u) 0
  have hb := (H v).le_of_opNorm_le (H.le_opNorm v) w
  rw [Real.norm_eq_abs, hv, hw, mul_one, mul_one] at hb
  have hle := hh.trans (mul_le_mul_of_nonneg_left hb hr.le)
  have hd' := mul_le_mul_of_nonneg_left hle hk.le
  rw [← mul_assoc, show gapBaseCurvature S 0 * r = 1 from mul_inv_cancel₀ hk.ne',
    one_mul] at hd'
  linarith only [hd', hk]

end RemovableSingularityLean.IntrinsicFlux
