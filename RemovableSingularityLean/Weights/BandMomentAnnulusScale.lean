/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusRadius
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing variable and fixed caps under dilation

§7. Compare intrinsic distances before taking either
infimum. The physical cap controls points at which the rescaled
curvature is less than one.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ENNReal NNReal

local notation "E" => ENNReal.ofReal

private theorem band_moment_annulus_distance {S V : Set E3} {R : ℝ} (hR : 0 < R)
    (hm : ∀ z ∈ V, R • z ∈ S) (y z : E3) :
    intrinsicEDist S (R • y) (R • z) ≤ E R * intrinsicEDist V y z := by
  let f := fun w : E3 => R • w
  let L : ℝ≥0 := ⟨R,hR.le⟩
  have hf : LipschitzWith L f := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    unfold f
    change dist (R • a) (R • b) ≤ R * dist a b
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hR.le]
  have hn := (ENNReal.ofReal_pos.mpr hR).ne'
  unfold intrinsicEDist
  simp_rw [ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun γ hγ => ?_
  let p := γ.map hf.continuous
  have hp : range p ⊆ S := by
    rintro _ ⟨t,rfl⟩
    exact hm _ (hγ (mem_range_self t))
  refine iInf₂_le_of_le p hp ?_
  have he : EqOn p.extend (f ∘ γ.extend) (Icc 0 1) := fun _ ht =>
    (p.extend_apply ht).trans (congrArg f (γ.extend_apply ht).symm)
  have hb := (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le
    (show MapsTo γ.extend (Icc 0 1) univ from mapsTo_univ _ _)
  rw [← ENNReal.ofReal_coe_nnreal] at hb
  rw [eVariationOn.congr he]
  exact hb

theorem band_moment_annulus_scale {S : Set E3} {R d : ℝ} {y : E3}
    (hs : embedded_surface S) (hR : R ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) (1/4096))
    (hy : R • y ∈ S) (hlo : 1/32 ≤ ‖y‖) (hhi : ‖y‖ ≤ 1/8) :
    let V := {z : E3 | R • z ∈ S}
    let x := R • y
    let p := cappedRadius S (‖x‖/100) x
    let q := cappedRadius V d y
    d * p ≤ R * q ∧ R * q ≤ p := by
  intro V x p q
  have hr := hR.1
  have hx : ‖x‖ = R * ‖y‖ := by rw [show x = R • y from rfl,norm_smul,Real.norm_of_nonneg hr.le]
  have hp : p ≤ R := by
    unfold p
    refine (cappedRadius_le_cap (by positivity) S x).trans ?_
    rw [hx]
    linarith only [mul_le_mul_of_nonneg_left hhi hr.le,hr]
  have h₀ : 0 < ‖x‖ := by rw [hx];exact mul_pos hr (lt_of_lt_of_le (by norm_num) hlo)
  have hc : embedded_surface V := by
    change embedded_surface ((fun z : E3 => R • z) ⁻¹' S)
    simpa only [zero_add] using embedded_surface_dilation (p := 0) hr hs
  have hk (z : E3) (hz : z ∈ V) :
      gapBaseCurvature V z = R * gapBaseCurvature S (R • z) := by
    have hz' : (0:E3) + R • z ∈ S := by rw [zero_add]; exact hz
    change gapBaseCurvature ((fun z : E3 => R • z) ⁻¹' S) z = _
    simpa only [zero_add] using gapBaseCurvature_dilation (p := 0) hr hs hz'
  have hn := (ENNReal.ofReal_pos.mpr hr).ne'
  unfold q p
  constructor
  · rw [← ENNReal.ofReal_le_ofReal_iff (mul_pos hr (cappedRadius_pos hc hd.1 hy)).le,
      ENNReal.ofReal_mul hr.le,ofReal_cappedRadius,mul_min_of_nonneg _ _ (bot_le : 0 ≤ E R)]
    refine le_min ?_ ?_
    · rw [← ENNReal.ofReal_mul hr.le,mul_comm R]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hd.1.le)
    simp_rw [ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
    refine le_iInf₂ fun z hz => ?_
    rw [mul_add,hk z hz,← ENNReal.ofReal_mul hr.le]
    let a := gapBaseCurvature S (R • z)
    have ha : 0 ≤ a := gapBaseCurvature_nonneg _ _
    have hr' : 0 < 1 + R * a := by positivity
    rcases le_total (R*a) 1 with h|h
    · refine le_trans ?_ (le_add_of_nonneg_left bot_le)
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc,mul_one]
      refine (mul_le_mul_of_nonneg_left hp hd.1.le).trans ?_
      rw [le_div_iff₀ hr',mul_comm d,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (show d * (1+R*a) ≤ 1 by
        linarith only [mul_le_mul_of_nonneg_left h hd.1.le,hd.2]) hr.le).trans (mul_one R).le
    rw [ENNReal.ofReal_mul hd.1.le]
    refine (mul_le_mul_right (ofReal_cappedRadius_le (S := S) (z := R • z) hz (‖x‖/100) x)
      (E d)).trans ?_
    rw [mul_add,← ENNReal.ofReal_mul hd.1.le]
    refine add_le_add ?_ ?_
    · refine (mul_le_of_le_one_left' (show E d ≤ 1 by
        rw [ENNReal.ofReal_le_one];linarith only [hd.2])).trans ?_
      exact band_moment_annulus_distance hr (V := V) (fun _ hz => hz) y z
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,div_le_div_iff₀ (by positivity) hr']
    change d * (1 + R*a) ≤ R * (1+a)
    have hh := mul_le_mul_of_nonneg_left h hd.1.le
    have hb := mul_le_mul_of_nonneg_right hd.2 (mul_nonneg hr.le ha)
    linarith only [hh,hb,hr,h]
  rw [← ENNReal.ofReal_le_ofReal_iff (cappedRadius_pos hs (by positivity : 0 < ‖x‖/100) hy).le,
    ofReal_cappedRadius]
  refine le_min ?_ (le_iInf₂ fun z hz => ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [hx]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((cappedRadius_le_cap hd.1.le V y).trans
      (by linarith only [hlo,hd.2])) hr.le
  let w := R⁻¹ • z
  have hw : R • w = z := smul_inv_smul₀ hr.ne' z
  have hw' : w ∈ V := by change R • w ∈ S; rwa [hw]
  rw [ENNReal.ofReal_mul hr.le]
  refine (mul_le_mul_right (ofReal_cappedRadius_le hw' d y) (E R)).trans ?_
  rw [mul_add,hk w hw',hw,← ENNReal.ofReal_mul hr.le]
  refine add_le_add ?_ ?_
  · have hm (u) (hu : u ∈ S) : R⁻¹ • u ∈ V := by
      change R • R⁻¹ • u ∈ S
      rwa [smul_inv_smul₀ hr.ne']
    have h := band_moment_annulus_distance (inv_pos.mpr hr) hm (R • y) z
    rw [inv_smul_smul₀ hr.ne'] at h
    refine (mul_le_mul_right h (E R)).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one,one_mul]
  have ha := gapBaseCurvature_nonneg S z
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hR.2]

end RemovableSingularityLean.Weights
