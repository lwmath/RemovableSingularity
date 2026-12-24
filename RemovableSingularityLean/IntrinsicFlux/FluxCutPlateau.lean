/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCutLipschitz
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The plateau on the good set

§5. Every good start has a relative neighborhood where
the cutoff is constant. Thus the derivative cost only occurs on
discarded starts, including the cores.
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

variable {Y : Set E3} {b : ℝ}

theorem flux_cut_plateau (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hY : Y ⊆ S ∩ V) (hb : b ∈ Ioc (0:ℝ) (1/8))
    {p : E3} (hp : p ∈ Y) :
    let χ := fluxTurnCut S Y (fluxRadius S P d k) b
    χ p = 1 ∧ gapBaseGradient S χ p = 0 := by
  intro χ
  let s := fluxRadius S P d k
  let a := tubeCutDistance S Y 1
  have hp' := (hY hp).1
  have hr := (flux_cut_window hsel (hY hp) hb).1
  have ht := (flux_cut_near (Y := Y) hs hp' hb hr).1
  have h₀ : a p = 0 := by
    have hu : (⨅ z : Y, D S z p) = 0 :=
      nonpos_iff_eq_zero.mp ((iInf_le _ (⟨p,hp⟩ : Y)).trans_eq (intrinsicEDist_self hp'))
    simp [a,tubeCutDistance,hu]
  have hlt : 8*a p < b*s p := by rw [h₀,mul_zero]; exact mul_pos hb.1 hr
  have h₁ : ContinuousWithinAt (fun z => 8*a z) S p :=
    continuousWithinAt_const.mul (tube_cut_distance_continuous hs p hp')
  have h₂ : ContinuousWithinAt (fun z => b*s z) S p := continuousWithinAt_const.mul ht
  have he : χ =ᶠ[𝓝[S] p] fun _ => 1 := by
    filter_upwards [h₁.eventually_lt h₂ hlt,mass_intrinsic_near hs hp' zero_lt_one] with z hz hd
    unfold χ fluxTurnCut
    rw [ite_eq_left (show ∃ x ∈ Y, D S x z < ⊤ from ⟨p,hp,hd.trans ENNReal.ofReal_lt_top⟩)]
    have hb' : 0 < b*s z := lt_of_le_of_lt (mul_nonneg (by norm_num)
      (show 0 ≤ a z from ENNReal.toReal_nonneg)) hz
    have h : 8*a z / (b*s z) < 1 := (div_lt_one hb').mpr hz
    exact (congrArg (max (0:ℝ)) (min_eq_left (by linarith only [h] :
      1 ≤ 2 - 8*a z / (b*s z)))).trans (max_eq_right zero_le_one)
  refine ⟨he.self_of_nhdsWithin hp',?_⟩
  simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hp',
    fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]

theorem flux_cut_patch (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hY : Y ⊆ S ∩ V) (hb : b ∈ Ioc (0:ℝ) (1/8)) :
    let s := fluxRadius S P d k
    let χ := fluxTurnCut S Y s b
    let U := fluxTurnDomain S Y s b
    embedded_surface U ∧ LocallyLipschitzOn U χ ∧ ∀ p ∈ U, 0 < s p := by
  intro s χ U
  have hu : U ⊆ S := fun _ h => h.1
  have hpos : ∀ p ∈ U, 0 < s p := by
    rintro p ⟨hp,x,hx,hd⟩
    have hbound := hsel.2.2.2.2.2.2.1
    have he := (hbound x (hY hx)).1
    have he' : fluxEnvelope S P d k p < ⊤ := (flux_envelope_step S P d k p x).trans_lt
      (ENNReal.add_lt_top.mpr ⟨he,hd.trans ENNReal.ofReal_lt_top⟩)
    have h := (flux_radius_lipschitz he he').trans_lt hd
    rw [edist_dist,Real.dist_eq,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at h
    have h₀ := (flux_cut_window hsel (hY hx) hb).1
    change |s x - s p| < b*s x at h
    change 0 < s x at h₀
    exact lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_right hb.2 h₀.le,h₀] :
      0 ≤ s x - b*s x) (by linarith only [(abs_lt.mp h).2] : s x - b*s x < s p)
  refine ⟨?_,?_,hpos⟩
  · intro p hp
    have he : S =ᶠ[𝓝 p] U := by
      filter_upwards [mem_nhdsWithin_iff_eventually.mp (flux_turn_domain_open hs hp)] with z hz
      exact ⟨hz,fun h => hu h⟩
    exact (hs p (hu hp)).imp fun _ h => h.congr he
  intro p hp
  obtain ⟨W,hw,hl⟩ := (flux_cut_near (Y := Y) hs (hu hp) hb (hpos p hp)).2.1
  exact ⟨_,W,nhdsWithin_mono p hu hw,hl⟩

end RemovableSingularityLean.IntrinsicFlux
