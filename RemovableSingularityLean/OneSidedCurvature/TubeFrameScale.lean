/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTangentBase
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Rescaling a translated graph in the common coordinates

§6. Absorb the normal translation into the height profile
and rescale height and base by the same factor. The resulting graph
has the original slope at the corresponding parameter.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_frame_scale {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {ρ d t K : ℝ} (hT : embedded_surface T) (hρ : 0 < ρ) (hd : 0 < d)
    (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hK : K ≤ 2)
    (hu : ∀ z ∈ ball 0 d, ContDiffAt ℝ 2 u z)
    (hp : ∀ z ∈ ball 0 d, ‖fderiv ℝ u z‖ ≤ K)
    (hm : ∀ z ∈ ball 0 d, c + t • e + ρ • (i z + u z • e) ∈ T) :
    let v := fun z : Plane => t / (ρ * d) + d⁻¹ * u (d • z)
    tubeWallUnit T c e (ρ * d) i v ∧
      ∀ z ∈ ball 0 1, fderiv ℝ v z = fderiv ℝ u (d • z) ∧ ‖fderiv ℝ v z‖ ≤ K := by
  intro v
  have hz (z : Plane) (h : z ∈ ball 0 1) : d • z ∈ ball (0 : Plane) d := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_lt_of_lt_one_right hd (mem_ball_zero_iff.mp h)
  have hD (z : Plane) : fderiv ℝ v z = fderiv ℝ u (d • z) := by
    unfold v
    rw [fderiv_const_add]
    change fderiv ℝ (d⁻¹ • (fun y : Plane => u (d • y))) z = _
    rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,inv_smul_smul₀ hd.ne']
  have hb (z : Plane) (h : z ∈ ball 0 1) : ‖fderiv ℝ v z‖ ≤ K := by
    rw [hD]
    exact hp _ (hz z h)
  refine ⟨tube_tangent_base hT (mul_pos hρ hd) he hi ?_ (fun z h => (hb z h).trans hK) ?_,
    fun z h => ⟨hD z,hb z h⟩⟩
  · intro z h
    have hc : ContDiffAt ℝ 2 (fun y : Plane => d • y) z := contDiffAt_id.const_smul d
    exact contDiffAt_const.add (contDiffAt_const.mul ((hu _ (hz z h)).comp z hc))
  intro z h
  have ht : ρ * d * v z = t + ρ * u (d • z) := by
    unfold v
    rw [mul_add,mul_div_cancel₀ _ (mul_pos hρ hd).ne',mul_assoc,← mul_assoc d,
      mul_inv_cancel₀ hd.ne',one_mul]
  rw [smul_add,← mul_smul (ρ * d) (v z),ht,add_smul,mul_smul,mul_smul,
    ← map_smul,add_left_comm (ρ • i (d • z)),← smul_add,← add_assoc]
  exact hm _ (hz z h)

end RemovableSingularityLean.OneSidedCurvature
