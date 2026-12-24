/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.TangentScale
import RemovableSingularityLean.LocalGeometry.SLScale
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rescaling the tangent graph at a curvature peak

§5. The rescaled Hessian has norm at most eight.
Integrating from the horizontal tangent plane gives the slope bound
on the fixed disk. Its image is the same surface patch as before.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem flux_peak_chart {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {t : ℝ} (ht : 0 < t)
    (h : IsTangentGraphDisk S p i n u (tangentFraction 1 * t) (8 * (1/t))) :
    ∃ v : Plane → ℝ,
      let R := tangentFraction 1
      let X := fun y => p + t • (i y + v y • n)
      ‖n‖ = 1 ∧ (∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) ∧ v 0 = 0 ∧ D v 0 = 0 ∧
      ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 v y ∧ ‖D v y‖ ≤ 1 ∧ ‖D (D v) y‖ ≤ 54 ∧
        ‖i y + v y • n‖ ≤ 1 ∧ X y ∈ S ∧ X '' ball 0 R ∈ 𝓝[S] (X y) ∧
        intrinsicEDist S p (X y) < ENNReal.ofReal t := by
  obtain ⟨hn,hi,hu,hd,hc,_,hb,P,_,hP,hG,_⟩ := h
  let v := fun z => t⁻¹ * u (t • z)
  refine ⟨v,?_⟩
  intro R X
  have hR : R ≤ 1/8 := by norm_num [R,tangentFraction]
  have h0 : (0 : Plane) ∈ ball 0 R := mem_ball_self (tangentFraction_pos zero_le_one)
  have hball (y : Plane) : t • y ∈ ball 0 (R*t) ↔ y ∈ ball 0 R := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul_of_nonneg ht.le,
      mul_comm R, mul_lt_mul_iff_right₀ ht]
  have hX (y : Plane) : X y = tangentGraph p i n u (t • y) := by
    unfold X tangentGraph v
    rw [map_smul, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have h₀ : v 0 = 0 := by simp [v,hu]
  obtain ⟨h₁,_,h₂⟩ := slope_scale u 0 ht
  simp only [zero_add] at h₁ h₂
  have hd₀ : D v 0 = 0 := by rw [show D v 0 = D u (t • (0 : Plane)) from h₁ 0, smul_zero, hd]
  refine ⟨hn, ?_, h₀, hd₀, ?_⟩
  · intro w
    constructor
    · intro hw
      refine ⟨P w, ?_⟩
      simpa only [hw, zero_smul, add_zero] using hP w
    rintro ⟨z,rfl⟩
    exact hi z
  have hv (y) (hy : y ∈ ball (0 : Plane) R) : ContDiffAt ℝ 2 v y := by
    have hc' := hc.contDiffAt (isOpen_ball.mem_nhds ((hball y).mpr hy))
    exact (hc'.comp (f := fun z => t • z) y (contDiffAt_id.const_smul t)).const_smul t⁻¹
  have hh (y) (hy : y ∈ ball (0 : Plane) R) : ‖D (D v) y‖ ≤ 8 := by
    refine (h₂ y).trans_le ((mul_le_mul_of_nonneg_left (hb _ ((hball y).mpr hy)) ht.le).trans_eq ?_)
    field_simp
  have hconv := convex_ball (0 : Plane) R
  have hs (y) (hy : y ∈ ball (0 : Plane) R) : ‖D v y‖ ≤ 1 := by
    have h' := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hv z hz).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      hh h0 hy
    rw [hd₀,sub_zero,sub_zero] at h'
    linarith only [h',hR,mem_ball_zero_iff.mp hy]
  intro y hy
  obtain ⟨hmem,_,_,hne,hdist⟩ := hG _ ((hball y).mpr hy)
  refine ⟨hv y hy, hs y hy, (hh y hy).trans (by norm_num), ?_, (hX y).symm ▸ hmem, ?_, ?_⟩
  · have h' := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hv z hz).differentiableAt (by decide)) hs h0 hy
    rw [h₀,sub_zero,sub_zero,one_mul] at h'
    refine (norm_add_le _ _).trans ?_
    rw [i.norm_map, norm_smul, hn, mul_one]
    linarith only [h',hR,mem_ball_zero_iff.mp hy]
  · rw [hX]
    refine mem_of_superset hne ?_
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨t⁻¹ • a, ?_, ?_⟩
    · rwa [← hball, smul_inv_smul₀ ht.ne']
    rw [hX, smul_inv_smul₀ ht.ne']
  rw [hX]
  refine hdist.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left ht.le (by linarith only [hR])

end RemovableSingularityLean.IntrinsicFlux
