/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightTilt
public import RemovableSingularityLean.RemovalCriteria.WhiteLift
import RemovableSingularityLean.LocalGeometry.TangentCosine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizontal projection at small relative tilt

§4. The reference graph can have slope one.
Control the vertical component of a tangent vector by its
horizontal part and the tangential derivative of the height.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {e : E3} {w : E3 → ℝ} {i : Plane →ₗᵢ[ℝ] E3}
local notation "P" => i.toContinuousLinearMap.adjoint

theorem tube_slab_projection {x : E3} (hs : embedded_surface S) (hx : x ∈ S)
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hw : ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e)) (hd : ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1)
    (hf : tubeTilt S e w x < 1 / 8) (v : E3) (hv : ⟪gapBaseNormal S x x,v⟫ = 0) :
    ‖v‖ ≤ 2 * ‖P v‖ := by
  let h := graphHeight e w
  have hp := white_projection_split he hi
  have hh : h = (innerSL ℝ e) - w ∘ (i.toContinuousLinearMap.comp P) := by
    funext y
    change ⟪e,y⟫ - w (y - ⟪e,y⟫ • e) = ⟪e,y⟫ - w (i (P y))
    rw [hp]
  have hpx : i.toContinuousLinearMap.comp P x = x - ⟪e,x⟫ • e := hp x
  have hc : DifferentiableAt ℝ w (i.toContinuousLinearMap.comp P x) := by
    rw [hpx]
    exact hw.differentiableAt (by decide)
  have heq : fderiv ℝ h x v = ⟪e,v⟫ - fderiv ℝ w (x - ⟪e,x⟫ • e) (i (P v)) := by
    have hu := (innerSL ℝ e).hasFDerivAt.sub
      (hc.hasFDerivAt.comp x (i.toContinuousLinearMap.comp P).hasFDerivAt)
    rw [hh,hu.fderiv,hpx]
    rfl
  obtain ⟨hj,hj',_⟩ := graphHeight_jet_bounds he hw hd le_rfl
  have hg : ‖gradient h x‖ ≤ 2 := ((toDual ℝ E3).symm.norm_map _).trans_le hj'
  have hg' : 0 < ‖gradient h x‖ := by
    have hu : ⟪gradient h x,e⟫ = 1 := by
      rw [inner_gradient_left]
      exact leaf_axial_derivative (graphHeight_translate he w) (hj.differentiableAt (by decide))
    have hu' := abs_real_inner_le_norm (gradient h x) e
    rw [hu,abs_one,he,mul_one] at hu'
    exact zero_lt_one.trans_le hu'
  have hsmall : ‖gapBaseGradient S h x‖ ≤ 1 / 4 := by
    have hu := (div_lt_iff₀ hg').mp hf
    exact hu.le.trans (by linarith only [hg])
  have ht : |fderiv ℝ h x v| ≤ 1 / 4 * ‖v‖ := by
    obtain ⟨g,hg₀,hgn⟩ := exists_tangent_equation hs hx
    have hv' : ⟪gapBaseGradient S h x,v⟫ = fderiv ℝ h x v := by
      rw [higher_gradient_local hs hx hg₀ (hj.differentiableAt (by decide)),← hgn,
        inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero,inner_gradient_left]
    rw [← hv']
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have hvert : |⟪e,v⟫| ≤ 1 / 4 * ‖v‖ + ‖P v‖ := by
    have h₁ := (fderiv ℝ w (x - ⟪e,x⟫ • e)).le_of_opNorm_le hd (i (P v))
    rw [Real.norm_eq_abs,i.norm_map,one_mul] at h₁
    rw [heq] at ht
    exact (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp ht).1,
      (abs_le.mp ht).2,(abs_le.mp h₁).1,(abs_le.mp h₁).2]))
  have hsq : ‖P v‖ ^ 2 = ‖v‖ ^ 2 - |⟪e,v⟫| ^ 2 := by
    rw [← i.norm_map (P v),hp,norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm v e,norm_smul,he,Real.norm_eq_abs,sq_abs]
    simp only [mul_one,sq_abs]
    ring
  by_contra! hno
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hvert 2
  have h₂ : ‖P v‖ ^ 2 < (‖v‖ / 2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith only [hno]) (norm_nonneg _) (by decide)
  have h₃ : (1 / 4 * ‖v‖ + ‖P v‖) ^ 2 ≤ (3 / 4 * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hno]) 2
  linarith only [hsq,h₁,h₂,h₃,sq_nonneg ‖v‖]


end RemovableSingularityLean.OneSidedCurvature
