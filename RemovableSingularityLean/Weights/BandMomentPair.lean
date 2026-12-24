/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadiusReal
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.Weights.BandCurlTrace
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-!
# The cost of the exchange term on the rescaled window

§7. Apply the square test to the scaled divergence
and absorb the field term by completing the square in the same
quadratic form. No bound on a derivative of the switching function
enters the energy coefficient.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_pair {F : E3 → E3 → ℝ} {S D : Set E3} {f d A q u : E3 → ℝ}
    {Y : E3 → E3} {C J : ℝ} (hs : embedded_surface S) (hm : MeasurableSet D)
    (hd : D ⊆ S) (hz : ∀ x ∈ S, f x ≠ 0 → x ∈ D)
    (hx : ∀ x ∈ D, 0 < ‖x‖) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (hl : ∃ L, LipschitzOnWith L f D) (hk : HasCompactSupport (D.domRestrict f))
    (ht : ∀ ψ : E3 → ℝ, (∃ L, LipschitzOnWith L ψ D) → HasCompactSupport (D.domRestrict ψ) →
      let u := fun y => ψ y * d y
      let g := fun y => ⟪fluxIntrinsicTensor F S y (Y y),gapBaseGradient S ψ y⟫
      IntegrableOn u D μ ∧ IntegrableOn g D μ ∧ (∫ y in D, u y ∂μ) = (∫ y in D, g y ∂μ) ∧
        ∀ᵐ y ∂(μ).restrict D, DifferentiableWithinAt ℝ ψ S y)
    (hu : Measurable u) (hu' : ∀ x ∈ D, 0 ≤ u x) :
    let P := fun x => joP F (x,gapBaseNormal S x x)
    let r := fun x => d x - A x - q x - u x
    let L := fun x => f x^2*(C+|r x|)
    let W := fluxOrdinaryEnergy S f
    let U := fun x => f x^2*u x
    (∀ x ∈ D, (∀ v, 0 ≤ P x v v ∧ P x v v ≤ J*‖v‖^2) ∧
      (∀ v, P x v (Y x) = P x (Y x) v) ∧
      (f x ≠ 0 → P x (Y x) (Y x) ≤ A x ∧ -C ≤ q x)) →
    IntegrableOn W S μ → IntegrableOn L S μ →
    IntegrableOn U S μ ∧ (∫ x in S, U x ∂μ) ≤ J*(∫ x in S, W x ∂μ) + ∫ x in S, L x ∂μ := by
  intro P r L W U hP hW hL
  have hdf := (ht f hl hk).2.2.2
  obtain ⟨b,hb⟩ := hl
  obtain ⟨hk',hl'⟩ := (tube_product_lip (v := f) hk ⟨b,hb⟩
    (fun _ _ => ⟨Set.univ,Filter.univ_mem,b,hb.mono inter_subset_left⟩)).1
  obtain ⟨ha,hg,he,_⟩ := ht (f*f) hl' hk'
  let a := fun x => (f*f) x * d x
  let g := fun x => ⟪fluxIntrinsicTensor F S x (Y x),gapBaseGradient S (f*f) x⟫
  let B := fun x => J*W x + L x
  have hi : IntegrableOn B S μ := (hW.const_mul J).add hL
  have hi' : IntegrableOn (fun x => B x + (a x-g x)) D μ := (hi.mono_set hd).add (ha.sub hg)
  have he' : (∫ x in D, a x - g x ∂μ) = 0 := by
    rw [integral_sub ha hg,show (∫ x in D, a x ∂μ) = ∫ x in D, g x ∂μ from he,sub_self]
  have hle : ∀ᵐ x ∂(μ).restrict D, U x ≤ B x + (a x-g x) := by
    filter_upwards [hdf,ae_restrict_mem hm] with x hf h
    obtain ⟨hp,hp',hv⟩ := hP x h
    let G := gapBaseGradient S f x
    have hc := band_curl_test_square (F := F) hs (hd h) (hx x h) hf (Y x)
    have h₀ := band_curl_test_bound (P x) (Y x) G
      (f := f x) (R := 1) (d := d x) (A := A x) (Q := q x) (u := u x) (C := C)
      (fun v => (hp v).1) (hp' _) (by simpa only [one_smul] using hv)
    rw [one_pow,one_mul,one_mul,one_mul] at h₀
    have hw : P x G G ≤ J*W x := (hp G).2.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : 0 ≤ (1+gapBaseCurvature S x^2)*f x^2)) hJ)
    unfold a g
    rw [hc,Pi.mul_apply,← sq]
    exact h₀.trans (add_le_add_left (add_le_add_left hw _) _)
  have hiU : IntegrableOn U D μ := by
    have hU : AEMeasurable U ((μ).restrict D) :=
      ((hb.continuousOn.aemeasurable hm).pow_const (2:ℕ)).mul hu.aemeasurable
    refine hi'.mono' hU.aestronglyMeasurable ?_
    filter_upwards [hle,ae_restrict_mem hm] with x h h'
    rwa [Real.norm_of_nonneg (show 0 ≤ U x from mul_nonneg (sq_nonneg _) (hu' _ h'))]
  have hout (x) (h : x ∈ S \ D) : U x = 0 := by
    have : f x = 0 := not_not.mp (mt (hz x h.1) h.2)
    simp [U,this]
  constructor
  · refine ((integrable_indicator_iff hm).mpr hiU).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x h
    by_cases h' : x ∈ D
    · exact indicator_of_mem h' _
    exact (indicator_of_notMem h' _).trans (hout x ⟨h,h'⟩).symm
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_gap_surface hs) hd hout]
  refine (integral_mono_ae hiU hi' hle).trans ?_
  have hdiff : IntegrableOn (fun x => a x - g x) D μ := ha.sub hg
  rw [integral_add (hi.mono_set hd) hdiff,he',add_zero]
  have hB : ∀ᵐ x ∂(μ).restrict S, 0 ≤ B x := by
    filter_upwards with x
    unfold B L W fluxOrdinaryEnergy
    positivity
  refine (setIntegral_mono_set hi hB (Filter.Eventually.of_forall fun _ h => hd h)).trans_eq ?_
  unfold B
  rw [integral_add (hW.const_mul J) hL,integral_const_mul]

end RemovableSingularityLean.Weights
