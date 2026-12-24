/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The base scale throughout the graph domain

§5. Compare the radius at a base point with that of
a starting center. Use the same intrinsic ball to bound the height
times the base curvature.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => intrinsicEDist


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {ν : E3 → E3} {F : ℝ → E3 → E3 → Prop} {D₁ : E3 → ℝ≥0∞}
    {δ c b : ℝ}

theorem flux_sheet_scale (hsel : FluxTurnSelection S V K H d k P A T)
    (hY : FluxTurnEnds S V Y ν (fluxRadius S P d k) F D₁ δ c)
    (hδ : δ ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc (0:ℝ) (1/8)) (hsmall : 3*b ≤ δ)
    {x p : E3} (hx : x ∈ Y) (hp : p ∈ S)
    (hd : D S x p < E (b * fluxRadius S P d k x))
    {t : ℝ} (ht : |t| ≤ 36*δ*fluxRadius S P d k x) :
    let s := fluxRadius S P d k
    0 < s p ∧ |t| / s p ≤ 72*δ ∧ |t| ≤ 144*δ ∧ |t| * gapBaseCurvature S p ≤ 144*δ := by
  intro s
  obtain ⟨hx',_,_,hr,_⟩ := hY.1 x hx
  obtain ⟨_,_,_,_,_,_,hbound,_,_,hrad,_⟩ := hsel
  have he := (hbound x hx').1
  have he' : fluxEnvelope S P d k p < ⊤ :=
    (flux_envelope_step S P d k p x).trans_lt
      (ENNReal.add_lt_top.mpr ⟨he,hd.trans ENNReal.ofReal_lt_top⟩)
  have h := (flux_radius_lipschitz he he').trans hd.le
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (mul_pos hb.1 hr).le] at h
  have hδ' := hδ.1
  have hhalf : s x ≤ 2*s p := by
    change 0 < s x at hr
    change |s x-s p| ≤ b*s x at h
    linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hb.2 hr.le,hr]
  have hr' : 0 < s p := by linarith only [hhalf,show 0 < s x from hr]
  obtain ⟨_,hu,_,_,_,hA,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 x hx'
  have hb' : b ≤ 1/4 := by linarith only [hsmall,hδ.2]
  have ha := hA p hp (hd.le.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hb' hr.le)))
  change 1/4*s x ≤ 1 at hu
  change 1/4*s x * gapBaseCurvature S p ≤ 1 at ha
  change |t| ≤ 36*δ*s x at ht
  refine ⟨hr',(div_le_iff₀ hr').mpr ?_,?_,?_⟩
  · linarith only [ht,mul_le_mul_of_nonneg_left hhalf hδ'.le]
  · linarith only [ht,mul_le_mul_of_nonneg_left hu hδ'.le]
  linarith only [mul_le_mul_of_nonneg_right ht (gapBaseCurvature_nonneg S p),
    mul_le_mul_of_nonneg_left ha hδ'.le]

end RemovableSingularityLean.IntrinsicFlux
