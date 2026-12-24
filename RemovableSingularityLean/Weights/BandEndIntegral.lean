/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCore
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth inverse moment at the ends of the band

§6. On the next domain the cutoff bounds the inverse fourth
power explicitly. The initial inverse moment dominates the initial
weight and supplies the tail estimate on every measurable end set.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric OneSidedCurvature MeasureTheory

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

private theorem band_end_cutoff (L : ℝ) :
    (bandCutoff L / 10) ^ (-4 : ℝ) = 10 ^ 4 * exp ((4 / 1000) * L) := by
  rw [rpow_neg_eq_inv_rpow,inv_div,rpow_ofNat,div_pow,bandCutoff,← exp_nat_mul,
    div_eq_mul_inv (10 ^ 4),← exp_neg]
  congr 2
  ring

theorem band_end_integral {S : Set E3} {δ : ℕ → ℝ} {M η₀ A B : ℝ}
    {W V : E3 → ℝ} {i : ℕ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hη : 0 < η₀) (hA : 0 ≤ A) (hw : ∀ x ∈ S, 0 < W x)
    (hV : Measurable ((countDomain S M δ (i+1)).indicator V))
    (hv : ∀ x ∈ countDomain S M δ (i+1), 0 ≤ V x ∧ V x ≤ A * W x)
    (hi : IntegrableOn (fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀)))
      (S ∩ initialBand M 0) radialMeasure)
    (htail : ∀ U : Set E3, MeasurableSet U → U ⊆ initialBand M 0 →
      (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
      (∫ x in S ∩ U, W x * relativeCurvatureRadius S x ^ (-(2 + η₀)) ∂radialMeasure) ≤ B) :
    ∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
      (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
      let f := fun x => V x * relativeCurvatureRadius S x ^ (-4 : ℝ)
      IntegrableOn f U radialMeasure ∧
        (∫ x in U, f x ∂radialMeasure) ≤ A * (10 ^ 4 * exp ((4 / 1000) * (δ (i+1)*M))) * B := by
  intro U hu hU hend f
  let L := δ (i+1) * M
  let C := 10 ^ 4 * exp ((4 / 1000) * L)
  let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀))
  have hS : U ⊆ S := fun _ hx => (hU hx).1.1
  have hband : U ⊆ initialBand M 0 := fun _ hx => count_band_subset _ _ (hU hx).1.2
  have hg : IntegrableOn g U radialMeasure := hi.mono_set (subset_inter hS hband)
  have ht := htail U hu hband hend
  rw [inter_eq_right.mpr hS] at ht
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (x) (hx : x ∈ U) : 0 ≤ f x ∧ f x ≤ A * C * g x := by
    let d := relativeCurvatureRadius S x
    have hc : bandCutoff L / 10 < d := (hU hx).2.resolve_left (Nat.succ_ne_zero i)
    have hc0 : 0 < bandCutoff L / 10 := div_pos (exp_pos _) (by norm_num)
    have hd := hc0.trans hc
    have hn : 0 < ‖x‖ := (hU hx).1.2.1
    have hd' : d ≤ 1 := (div_le_iff₀ hn).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hn]))
    have hpow : d ^ (-4 : ℝ) ≤ C :=
      (rpow_le_rpow_of_nonpos hc0 hc.le (by norm_num : (-4 : ℝ) ≤ 0)).trans_eq (band_end_cutoff L)
    have hw' := (hw x (hS hx)).le
    have hgw : W x ≤ g x := le_mul_of_one_le_right hw'
      (one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (by linarith only [hη] : -(2 + η₀) ≤ 0))
    obtain ⟨hpos,hle⟩ := hv x (hU hx)
    exact ⟨mul_nonneg hpos (rpow_nonneg hd.le _),
      (mul_le_mul hle hpow (rpow_nonneg hd.le _) (mul_nonneg hA hw')).trans
        ((mul_right_comm A (W x) C).trans_le (mul_le_mul_of_nonneg_left hgw (mul_nonneg hA hC)))⟩
  have hm : AEMeasurable V (radialMeasure.restrict U) :=
    hV.aemeasurable.congr ((ae_restrict_mem hu).mono fun _ hx => indicator_of_mem (hU hx) V)
  have hd : AEMeasurable (relativeCurvatureRadius S) (radialMeasure.restrict U) :=
    ((initial_radius_continuous hs hp).mono hS).aemeasurable hu
  have hf : IntegrableOn f U radialMeasure := by
    refine (hg.const_mul (A*C)).mono' (hm.mul (hd.pow_const (-4 : ℝ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hu] with x hx
    rw [Real.norm_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  refine ⟨hf,(setIntegral_mono_on hf (hg.const_mul (A*C)) hu (fun x hx => (hb x hx).2)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg hA hC)

end RemovableSingularityLean.Weights
