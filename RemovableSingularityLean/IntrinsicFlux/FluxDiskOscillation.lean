/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
public import RemovableSingularityLean.IntrinsicFlux.FluxDiskGradient
public import RemovableSingularityLean.IntrinsicFlux.FluxDiskPoincare
import RemovableSingularityLean.IntrinsicFlux.FluxDiskArea
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillation on the actual tangent graph

§5. The projection and the graph compare the two area
measures. Pull the tangential energy back and use the half-chord
estimate to choose one constant on the surface patch.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure Plane
local notation "D" => fderiv ℝ

attribute [local instance] sv_plane_haar

local notation "σ" => surfaceMeasure E3

theorem flux_disk_oscillation {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {R H : ℝ} {f : E3 → ℝ} {L : ℝ≥0}
    (hs : embedded_surface S) (hR : 0 < R) (h : IsTangentGraphDisk S p i n u R H)
    (hl : LipschitzOnWith L f S) (hm : AEMeasurable (fluxEnergy S f) ((σ).restrict S)) :
    let Y := tangentGraph p i n u '' ball 0 R
    MeasurableSet Y ∧ Y ⊆ S ∧ σ Y ≤ E (4 * R^2) * μ (ball 0 1) ∧
    ∃ c : ℝ, (∫⁻ x in Y, E ((f x-c)^2) ∂σ) ≤ E (256 * R^2) * ∫⁻ x in Y, fluxEnergy S f x ∂σ := by
  intro Y
  let X := tangentGraph p i n u
  let B := ball (0:Plane) R
  let ν := Measure.map X ((μ).restrict B)
  obtain ⟨hlX,hgrad⟩ := flux_disk_gradient hs h hl
  obtain ⟨hY,hν,ha⟩ := flux_disk_area h hlX
  obtain ⟨_,_,_,_,_,_,_,P,_,_,hp,_⟩ := h
  have ht : MapsTo X B S := fun y hy => (hp y hy).1
  have hX : AEMeasurable X ((μ).restrict B) := hlX.continuousOn.aemeasurable measurableSet_ball
  refine ⟨hY,ht.image_subset,?_,?_⟩
  · have harea : (σ).restrict Y univ ≤ ((4 : ℝ≥0∞) • ν) univ := ha univ
    rw [Measure.restrict_apply_univ,smul_apply,smul_eq_mul] at harea
    refine harea.trans_eq ?_
    unfold ν B
    rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,Measure.addHaar_ball_of_pos _ _ hR,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,mul_assoc]
    simp
  obtain ⟨c,hc⟩ := flux_disk_poincare hR (hl.comp hlX ht)
  let W := fluxEnergy S f
  have hW : AEMeasurable W ν :=
    hm.mono_measure (hν.trans (Measure.restrict_mono ht.image_subset le_rfl))
  have hd : (∫⁻ y in B, E (‖D (f ∘ X) y‖^2) ∂μ) ≤ 4 * ∫⁻ x in Y, W x ∂σ := by
    refine le_trans ?_ (mul_le_mul_right (lintegral_mono' hν (le_refl W)) 4)
    rw [lintegral_map' hW hX,← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono_ae ?_
    filter_upwards [hgrad] with y hy
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hy 2)).trans ?_
    change E ((2 * ‖gapBaseGradient S f (X y)‖)^2) ≤ 4 * W (X y)
    rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (show 0 ≤ (1 + gapBaseCurvature S (X y)^2) * f (X y)^2 by positivity))) _
  let g := fun x => E ((f x-c)^2)
  refine ⟨c,(lintegral_mono' ha (le_refl g)).trans ?_⟩
  rw [lintegral_smul_measure,smul_eq_mul]
  refine (mul_le_mul_right ((lintegral_map_le g hX).trans
    (hc.trans (mul_le_mul_right hd _))) 4).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 256),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  unfold W
  ring

end RemovableSingularityLean.IntrinsicFlux
