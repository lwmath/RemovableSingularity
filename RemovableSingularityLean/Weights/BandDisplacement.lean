/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightSlope
public import RemovableSingularityLean.Weights.BandNormalDerivative
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Differential of the noncentral intersection map

§6. The height derivative costs one slope error. The
normal derivative costs another, since the chart radius is
at most the reciprocal of one plus the curvature.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace
local notation "Form" => E3 →L[ℝ] ℝ

open NormedSpace
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : E3 → ℝ}

theorem band_displacement (hpx : p x = x) (hmem : ∀ᶠ z in 𝓝 x, p z ∈ S)
    (hp : ContDiffAt ℝ 1 p x) (hn : ContDiffAt ℝ 1 n x)
    (hsign : ∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = n z ∨
      gapBaseNormal S (p z) (p z) = -n z)
    (h0 : 0 < ‖p x‖) (ha : ContDiffAt ℝ 1 a x)
    (hm : ∀ᶠ z in 𝓝 x, bandPoint (p z) (n z) (a z) ∈ S)
    (hs : embedded_surface S) (hx : x ∈ S)
    (hd : HasFDerivAt p (svProj (gapBaseNormal S x x)) x)
    (hb : 0 < b) (hb' : b ≤ cappedRadius S (‖x‖ / 100) x)
    (he : e = n x ∨ e = -n x)
    (hy : (|a x| * ‖p x‖) • e = (a x * ‖p x‖) • n x)
    {C K : ℝ} (h : tubeFixedHeight S x e b (|a x| * ‖p x‖) C K ε) :
    ‖fderiv ℝ (fun z => bandPoint (p z) (n z) (a z)) x -
      svProj (gapBaseNormal S x x)‖ ≤ 2 * ε := by
  have hunit := norm_gapBaseNormal hs hx
  have hnx : ‖n x‖ = 1 := by
    have hh := hsign.self_of_nhds
    rw [hpx] at hh
    rcases hh with h'|h' <;> simpa only [h',norm_neg] using hunit
  have hpd : ‖fderiv ℝ p x‖ ≤ 1 := by
    rw [hd.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact tube_proj_le hunit v
  obtain ⟨ht,hD⟩ := band_height_slope hpx hmem hp hn hsign h0 ha.continuousAt hm hs hpd hb he hy h
  have hnd := hn.differentiableAt one_ne_zero
  have hnorm := (band_normal_derivative hs hx hpx hmem hd hnd hsign).1
  have hB : b * ‖fderiv ℝ n x‖ ≤ 1 := by
    have hk : 0 ≤ gapBaseCurvature S x := Real.sqrt_nonneg _
    have hb'' := hb'.trans (cappedRadius_le_reciprocal hx _)
    have h' := (le_div_iff₀ (by linarith : 0 < 1 + gapBaseCurvature S x)).mp hb''
    exact (mul_le_mul_of_nonneg_left hnorm hb.le).trans (by linarith)
  let d := fun z => a z * ‖p z‖
  have hdc : ContDiffAt ℝ 1 d x := ha.mul (hp.norm ℝ (norm_pos_iff.mp h0))
  have hF := hd.add ((hdc.differentiableAt one_ne_zero).hasFDerivAt.smul hnd.hasFDerivAt)
  have heq : fderiv ℝ (fun z => bandPoint (p z) (n z) (a z)) x =
      svProj (gapBaseNormal S x x) +
        (d x • fderiv ℝ n x + (fderiv ℝ d x).smulRight (n x)) := hF.fderiv
  rw [heq,add_sub_cancel_left,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,show |d x| = |a x| * ‖p x‖ by simp only [d,abs_mul,abs_norm]]
    refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
    rw [mul_comm b,mul_assoc]
    exact mul_le_of_le_one_right ((norm_nonneg _).trans hD) hB
  rw [ContinuousLinearMap.norm_smulRight_apply,hnx,mul_one]
  exact hD

end RemovableSingularityLean.Weights
