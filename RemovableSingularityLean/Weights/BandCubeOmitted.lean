/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The cost of the omitted cubes for both measures

§6. Restrict the last step estimates to the omitted
part of the support. No bound on the new inverse moment is used.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal ContDiff

local notation "E" => ENNReal.ofReal

theorem band_cube_omitted {S A V : Set E3} {M J c α η C H τ : ℝ} {k φ : ℝ → ℝ}
    {δ : ℕ → ℝ} {j : ℕ} {W₀ W χ : E3 → ℝ}
    (hcost : bandStepCosts S M δ j W₀ W k α J c φ η C H τ)
    (hc : ContDiff ℝ ∞ φ) (hm : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : η ∈ Ioc (0:ℝ) 1) (hH : 8 ≤ H)
    (hL : 0 ≤ δ (j+1+1)*M)
    (hA : MeasurableSet A) (ha : A ⊆ S ∩ countBand M (j+1))
    (hcut : ∀ x ∈ A, bandCutoff (δ (j+1)*M) ≤ relativeCurvatureRadius S x)
    (hχ : ∀ x ∈ A, |χ x| ≤ 1)
    (hV : MeasurableSet V) (hloss : ∀ x ∈ A, x ∉ V →
      M/4 ≤ |logRadius x - M| ∨ relativeCurvatureRadius S x ≤ 8*bandCutoff (δ (j+1)*M)) :
    let Φ := countPhi S W k (bandExponent α c j) (δ (j+1)*M) J
    let U := countWeight (countCore S M δ (j+1)) W Φ c
    let ψ := bandPsi φ η (bandCutoff (δ (j+1+1)*M)/1000)
    ∀ P : E3 → ℝ, (P = fun x => χ x^2) ∨ (P = fun x => χ x^2 * ψ (relativeCurvatureRadius S x)) →
      bandCubeMass S A U P Vᶜ ≤ E τ + E τ := by
  intro Φ U ψ P hP
  let d := relativeCurvatureRadius S
  let D := fun x => E (U x * d x ^ (-2 : ℝ) * P x)
  let T := {x | M/4 ≤ |logRadius x - M|}
  let R := Vᶜ ∩ A
  have hT : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((show Measurable logRadius from measurable_norm.log.neg).sub
        (measurable_const (a := M))))
  have hR : MeasurableSet R := hV.compl.inter hA
  have hb : 0 < bandCutoff (δ (j+1)*M) := exp_pos _
  have hx (x) (hx : x ∈ A) : x ∈ countDomain S M δ (j+1) :=
    ⟨ha hx,Or.inr (by linarith only [hcut x hx,hb])⟩
  have hu (x) (hx' : x ∈ A) : 0 ≤ U x := (hcost.2.2.2.1 x (hx _ hx')).1.le
  have hd (x) (hx' : x ∈ A) : d x ≤ 1 := by
    have H₀ := (ha hx').2.1
    exact (div_le_one H₀).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans (by linarith only [H₀]))
  obtain ⟨hi,hs⟩ := hcost.2.2.2.2.2.2.1 (R ∩ T) (hR.inter hT)
    (fun x hx' => hx x hx'.1.2) (fun _ hx' => hx'.2)
  obtain ⟨hf,hf',hg,hg'⟩ := hcost.2.2.2.2.2.2.2 (R \ T) (hR.diff hT)
    (fun x hx' => hx x hx'.1.2) (fun x hx' =>
      ((hloss x hx'.1.2 hx'.1.1).resolve_left hx'.2).trans
        (mul_le_mul_of_nonneg_right hH hb.le))
  rw [bandCubeMass,withDensity_apply _ hV.compl,Measure.restrict_restrict hV.compl]
  change (∫⁻ x in R, D x ∂radialMeasure) ≤ _
  rw [← lintegral_inter_add_sdiff D R hT]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal hs.le)
    rw [ofReal_integral_eq_lintegral_ofReal hi ?_]
    · refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hR.inter hT)] with x hx'
      have h := hx'.1.2
      have hh := band_rare_both hc hm hl hr (hcut x h) (hd x h) hL hη (hχ x h)
      have ht : P x ≤ d x ^ (-η) := by
        rcases hP with rfl|rfl
        · exact hh.1
        exact hh.2
      have hpos := hb.trans_le (hcut x h)
      apply ENNReal.ofReal_le_ofReal
      change U x * d x ^ (-2:ℝ) * P x ≤ U x * d x ^ (-4:ℝ)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht
        (rpow_nonneg hpos.le _)).trans ?_) (hu x h)
      rw [← rpow_add hpos]
      exact rpow_le_rpow_of_exponent_ge hpos (hd x h) (by linarith only [hη.2])
    filter_upwards [ae_restrict_mem (hR.inter hT)] with x hx'
    exact mul_nonneg (hu x hx'.1.2) (rpow_nonneg (hb.trans_le (hcut x hx'.1.2)).le _)
  have H (x) (hx' : x ∈ R \ T) :
      0 ≤ U x * d x ^ (-2:ℝ) ∧ χ x^2 ≤ 1 ∧ 0 ≤ ψ (d x) := by
    have h := hx'.1.2
    have hd' := hb.trans_le (hcut x h)
    have hψ := band_psi_bounds hc hm hl hr hη.1
      (show 0 < bandCutoff (δ (j+1+1)*M)/1000 from div_pos (exp_pos _) (by norm_num))
      hd' (hd x h) (by
        have h₁ : bandCutoff (δ (j+1+1)*M) ≤ 1 :=
          exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hL)
        linarith only [h₁])
    refine ⟨mul_nonneg (hu x h) (rpow_nonneg hd'.le _),?_,(rpow_nonneg hd'.le _).trans hψ.1⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχ x h) 2
  rcases hP with rfl|rfl
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal hf'.le)
    rw [ofReal_integral_eq_lintegral_ofReal hf
      ((ae_restrict_mem (hR.diff hT)).mono (fun x hx' => (H x hx').1))]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (hR.diff hT)] with x hx'
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (H x hx').1 (H x hx').2.1)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hg'.le)
  rw [ofReal_integral_eq_lintegral_ofReal hg
    ((ae_restrict_mem (hR.diff hT)).mono (fun x hx' => mul_nonneg (H x hx').1 (H x hx').2.2))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (hR.diff hT)] with x hx'
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (H x hx').2.2 (H x hx').2.1) (H x hx').1)

end RemovableSingularityLean.Weights
