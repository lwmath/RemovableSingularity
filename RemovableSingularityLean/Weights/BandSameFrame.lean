/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCommonList
public import RemovableSingularityLean.Weights.BandSameBase
public import RemovableSingularityLean.Weights.BandHeightTangent
public import RemovableSingularityLean.Weights.BandNormalDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two normal heights in physical units

§6. Use one choice of normal for both
hits, then raise the logarithmic derivatives at the common base.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Set OneSidedCurvature LocalGeometry RemovalCriteria Filter
open scoped RealInnerProductSpace Topology ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a : ℝ} {i j : Plane →ₗᵢ[ℝ] E3}

open InnerProductSpace

theorem band_same_frame {p n : E3 → E3} {g h : E3 → ℝ} {u : ℝ → Plane → ℝ}
    {s t C L : ℝ} (hs : embedded_surface S) (hc : c ∈ S) (hr : 0 < ‖c‖)
    (ha : a = cappedRadius S (‖c‖/100) c / 16384)
    (hp : p c = c) (hm : ∀ᶠ z in 𝓝 c, p z ∈ S)
    (hdp : HasFDerivAt p (svProj (gapBaseNormal S c c)) c)
    (hn : DifferentiableAt ℝ n c)
    (hsg : ∀ᶠ z in 𝓝 c, gapBaseNormal S (p z) (p z) = n z ∨
      gapBaseNormal S (p z) (p z) = -n z)
    (hg : DifferentiableAt ℝ g c) (hg0 : g c = s*‖c‖)
    (hg' : ∀ᶠ z in 𝓝 c, p z + g z • n z ∈ S)
    (hh : DifferentiableAt ℝ h c) (hh0 : h c = t*‖c‖)
    (hh' : ∀ᶠ z in 𝓝 c, p z + h z • n z ∈ S)
    (hs₀ : 0 < s) (hst : s < t) (htL : t ≤ L)
    (hl : bandCommonList S c (n c) a L j u) (hC : 0 ≤ C)
    (hgap : ∀ i ∈ bandAtoms S c (n c) L, ∀ k ∈ bandAtoms S c (n c) L,
      ‖D (u k) 0 - D (u i) 0‖ ≤ C * (|k-i| * ‖c‖/a)) :
    relativeCurvatureRadius S c *
      ‖bandRaise c (D (fun z => Real.log (h z)) c) -
        bandRaise c (D (fun z => Real.log (g z)) c)‖ ≤
      81920*C * min 1 |Real.log (s/t)| := by
  have ht := hs₀.trans hst
  have hpos := cappedRadius_pos hs (by positivity : 0 < ‖c‖/100) hc
  have ha' : 0 < a := ha.symm ▸ div_pos hpos (by norm_num)
  have he := norm_gapBaseNormal hs hc
  have hd : ‖D p c‖ ≤ 1 := by
    rw [hdp.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact tube_proj_le he v
  have htan (v) : ⟪n c,D p c v⟫ = 0 := by
    rw [hdp.fderiv]
    have h := hsg.self_of_nhds
    rw [hp] at h
    rcases h with h|h
    · rw [← h]
      exact tube_proj_tangent he v
    have H := tube_proj_tangent he v
    rw [h,inner_neg_left,neg_eq_zero] at H
    rwa [h]
  have hunit : ∀ᶠ z in 𝓝 c, ‖n z‖ = 1 := by
    filter_upwards [hsg,hm] with z hz hm
    have H := norm_gapBaseNormal hs hm
    rcases hz with h|h <;> simpa only [h,norm_neg] using H
  have hdn : a * ‖D n c‖ ≤ 1 := by
    have hl' := (band_normal_derivative hs hc hp hm hdp hn hsg).1
    have h' := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one
      (gapBaseCurvature_nonneg S c))).mp (cappedRadius_le_reciprocal hc (‖c‖/100))
    rw [ha]
    linarith only [h',hpos,mul_le_mul_of_nonneg_left hl' hpos.le]
  have hs' : s ∈ bandAtoms S c (n c) L := by
    refine ⟨by rw [abs_of_pos hs₀];exact hst.le.trans htL,?_⟩
    simpa only [hp,hg0,bandPoint] using hg'.self_of_nhds
  have ht' : t ∈ bandAtoms S c (n c) L := by
    refine ⟨by rw [abs_of_pos ht];exact htL,?_⟩
    simpa only [hp,hh0,bandPoint] using hh'.self_of_nhds
  obtain ⟨_,hj,_,hz,hd₀,_,hu,ho⟩ := hl
  obtain ⟨h₁,he₁,_,_⟩ := hu s hs'
  obtain ⟨h₂,he₂,h₂',_⟩ := hu t ht'
  have H := hgap 0 hz s hs'
  rw [hd₀,sub_zero,sub_zero,abs_of_pos hs₀,← he₁] at H
  have H' := hgap s hs' t ht'
  rw [abs_of_pos (sub_pos.mpr hst),sub_mul,sub_div,← he₁,← he₂] at H'
  have hhq := band_same_base_log ha' hj h₁ h₂ hdp.differentiableAt hp htan hn hunit
    hg (by rw [hg0,he₁,mul_div_cancel₀ _ ha'.ne']) hg'
    hh (by rw [hh0,he₂,mul_div_cancel₀ _ ha'.ne']) hh' hd hdn
    (by rw [he₁];positivity) (ho 0 (mem_ball_self zero_lt_one) hs' ht' hst)
    ((le_abs_self _).trans (h₂'.trans (by norm_num))) hC H H'
  rw [hg0,hh0,mul_div_mul_right _ _ hr.ne'] at hhq
  let w := D (fun z => Real.log (h z)) c - D (fun z => Real.log (g z)) c
  have Hn : ‖bandRaise c w‖ = ‖c‖ * ‖w‖ := by
    change ‖‖c‖ • (toDual ℝ E3).symm w‖ = _
    rw [norm_smul,Real.norm_of_nonneg hr.le,LinearIsometryEquiv.norm_map]
  have hcap : cappedRadius S (‖c‖/100) c = 16384 * a := by
    rw [ha,mul_div_cancel₀ _ (by norm_num)]
  rw [← map_sub,Hn,relativeCurvatureRadius,hcap]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhq hr.le)
    (by positivity : 0 ≤ 16384 * a / ‖c‖)).trans_eq ?_
  field_simp
  ring

end RemovableSingularityLean.Weights
