/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDiskOscillation
public import RemovableSingularityLean.IntrinsicFlux.FluxWeightNear
public import RemovableSingularityLean.IntrinsicFlux.FluxWeightPoint
import RemovableSingularityLean.IntrinsicFlux.FluxWeightDisk
import RemovableSingularityLean.IntrinsicFlux.FluxWeightCancel
import RemovableSingularityLean.IntrinsicFlux.FluxWeightIntegral
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted curvature comparison on one graph

§5. Subtract the constant chosen by the disk
oscillation estimate. For the constant part use the unweighted
curvature estimate on a moving ball contained in that graph.
The curvature window controls both oscillation errors.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "D" => intrinsicEDist

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
local notation "ω" => surfaceMeasure Plane (ball 0 1)

theorem flux_weight_patch {u B : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T) (hu : u ∈ Ioc (0:ℝ) (1/1048576))
    (hB : 0 < B) (hpeak : ∀ x ∈ S ∩ V, ∀ b ∈ Ioc (0:ℝ) (1/4), u ∈ Ioc (0:ℝ) (b/2) →
      let s := fluxRadius S P d k
      let M := fluxCurvatureStar S s u x
      M ≤ 4 ∨ E (B * (b * s x * M)^2) ≤
        ∫⁻ y in {y ∈ S | D S x y < E (b * s x)}, E (gapBaseCurvature S y ^ 2) ∂μ)
    {J : Set E3} (hj : J ⊆ S ∩ V) {f : E3 → ℝ} {L : ℝ≥0}
    (hl : LipschitzOnWith L f S) (hm : AEMeasurable (fluxEnergy S f) ((μ).restrict S))
    {p : E3} (hp : p ∈ J) :
    let s := fluxRadius S P d k
    let r := s p / 1048576
    ∃ Y : Set E3, MeasurableSet Y ∧ Y ⊆ S ∧ (∀ x ∈ Y, D S p x ≤ E (64 * r)) ∧
      (∫⁻ y in {y ∈ J | D S p y < E (3 * r)}, fluxStarEnergy S s f u y ∂μ) ≤
        (16 + E (4 * 16^2 / B) * ω) * (1 + E (256 * 16^2)) * ∫⁻ y in Y, fluxEnergy S f y ∂μ := by
  intro s r
  have hr : 0 < r := div_pos ((flux_turn_curvature hs hsel).2.1 p (hj hp)).1 (by norm_num)
  have hR : 0 < 16 * r := by positivity
  obtain ⟨i,v,C,h⟩ := flux_weight_disk hs hsel (hj hp) hR (by change 16*r ≤ 1024*r; linarith)
  let Y := tangentGraph p i (gapBaseNormal S p p) v '' ball 0 (16 * r)
  obtain ⟨hY,hsub,ha,c,hc⟩ := flux_disk_oscillation hs hR h hl hm
  obtain ⟨_,_,_,_,_,_,_,Q,_,_,hG,hshort⟩ := h
  have hdist (x) (hx : x ∈ Y) : D S p x ≤ E (64 * r) := by
    obtain ⟨z,hz,rfl⟩ := hx
    exact (hG z hz).2.2.2.2.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hball : {y ∈ S | D S p y < E (16 * r)} ⊆ Y := by
    rintro y ⟨hy,hd⟩
    exact ⟨_,hshort y hy hd⟩
  have hsmall : {y ∈ J | D S p y < E (3 * r)} ⊆ Y := by
    rintro y ⟨hy,hd⟩
    exact hball ⟨(hj hy).1,hd.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hv : AEMeasurable (fun y => E ((f y-c)^2)) ((μ).restrict Y) :=
    (((hl.continuousOn.mono hsub).sub continuousOn_const).pow 2).aemeasurable hY |>.ennreal_ofReal
  refine ⟨Y,hY,hsub,hdist,flux_weight_integral hr hB hsmall
    (hm.mono_measure (Measure.restrict_mono hsub le_rfl)) hv ha hc ?_⟩
  intro g x hx
  obtain ⟨hn,hb,hmov⟩ := flux_weight_near hs hsel hu hpeak (hj hp) (hj hx.1) hx.2
  refine flux_weight_point hn hb (hmov.imp_right fun hhi => ?_)
  refine flux_weight_cancel (A := fun y => E (gapBaseCurvature S y ^ 2)) hr hB
    (hhi.trans (lintegral_mono' (Measure.restrict_mono hball le_rfl) le_rfl)) ?_ hY
  intro y hy
  have hn' := RemovalCriteria.gapBaseCurvature_nonneg S y
  refine flux_weight_constant (pow_le_pow_left₀ hn' ?_ 2)
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,_,_,_,_,hA,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 p (hj hp)
  have he : 64 * r ≤ 1 / 4 * s p := by unfold r at hr ⊢; linarith
  have hbound := hA y (hsub hy) ((hdist y hy).trans (ENNReal.ofReal_le_ofReal he))
  rw [← one_div,le_div_iff₀ hr,mul_comm]
  exact (mul_le_mul_of_nonneg_right (show r ≤ 1/4 * s p by linarith) hn').trans hbound

end RemovableSingularityLean.IntrinsicFlux
