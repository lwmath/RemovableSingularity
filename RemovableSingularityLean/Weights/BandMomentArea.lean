/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentWindow
public import RemovableSingularityLean.Weights.BandMomentDensity
import RemovableSingularityLean.LocalGeometry.ChartDilation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Returning the window integrals to radial area

§7. The area multiplier cancels the
inverse norm in the rescaled logarithmic field. It remains in the
moment and in the derivative of the annular cutoff. The transition
cost is integrated once in the common radial measure.
-/

public section

namespace RemovableSingularityLean.Weights

open Real MeasureTheory Set LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_area {U S : Set E3} {R : ℝ} (hR : 0 < R)
    (hu : MeasurableSet U) (hs : MeasurableSet S) (hx : ∀ x ∈ U, 0 < ‖x‖)
    {f g : E3 → ℝ} (hi : IntegrableOn f S μ)
    (hz : ∀ y ∈ S, R • y ∉ U → f y = 0)
    (he : ∀ x ∈ U, g x = (‖x‖/R)^2 * S.indicator f (R⁻¹ • x)) :
    IntegrableOn g U radialMeasure ∧
      (∫ x in U, g x ∂radialMeasure) = ∫ y in S, f y ∂μ := by
  let a := fun x : E3 => R⁻¹ • x
  have ha : MeasurableEmbedding a :=
    (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne')).measurableEmbedding
  have hm : (surfaceMeasure E3).restrict (a '' U) =
      ENNReal.ofReal ((R⁻¹)^2) • Measure.map a ((surfaceMeasure E3).restrict U) := by
    ext B hB
    rw [Measure.restrict_apply hB,smul_apply,Measure.map_apply ha.measurable hB,
      Measure.restrict_apply (ha.measurable hB),← Set.image_preimage_inter]
    simpa only [zero_add,a,smul_eq_mul] using surfaceMeasure_chart_dilation 0 (inv_pos.mpr hR) (a ⁻¹' B ∩ U)
  have ih : IntegrableOn (S.indicator f) (a '' U) μ :=
    ((integrable_indicator_iff hs).mpr hi).integrableOn
  unfold IntegrableOn at ih
  rw [hm,integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top] at ih
  have hi' := ha.integrable_map_iff.mp ih
  let w := fun x : E3 => ENNReal.ofReal (‖x‖ ^ (-2 : ℝ))
  have hw : Measurable w := (measurable_norm.pow_const (-2 : ℝ)).ennreal_ofReal
  have hf : ∀ᵐ x ∂(surfaceMeasure E3).restrict U, w x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => (w x).toReal • g x) =ᵐ[(surfaceMeasure E3).restrict U]
      (fun x => (R⁻¹)^2 * (S.indicator f ∘ a) x) := by
    filter_upwards [ae_restrict_mem hu] with x h
    have h₀ := hx x h
    unfold w
    rw [ENNReal.toReal_ofReal (rpow_nonneg h₀.le _),rpow_neg h₀.le,rpow_two,
      smul_eq_mul,he x h,Function.comp_apply,div_pow,div_eq_mul_inv,
      ← mul_assoc,← mul_assoc,inv_mul_cancel₀ (sq_pos_of_pos h₀).ne',one_mul,inv_pow]
  rw [IntegrableOn,radialMeasure,restrict_withDensity hu,
    integrable_withDensity_iff_integrable_smul' hw hf,
    integral_withDensity_eq_integral_toReal_smul hw hf]
  refine ⟨(hi'.const_mul _).congr heq.symm,?_⟩
  have hsub : a '' U ∩ S ⊆ S := inter_subset_right
  have he' : (∫ y in S, f y ∂μ) = ∫ y in a '' U, S.indicator f y ∂μ := by
    rw [setIntegral_indicator hs]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs hsub ?_
    intro y hy
    refine hz y hy.1 fun h => hy.2 ⟨⟨R • y,h,?_⟩,hy.1⟩
    exact inv_smul_smul₀ hR.ne' _
  rw [he',hm,integral_smul_measure,ha.integral_map,ENNReal.toReal_ofReal (sq_nonneg _),
    smul_eq_mul,integral_congr_ae heq,integral_const_mul]
  rfl

/-- The area and both vector factors in one annulus. The last identity
between logarithmic fields is needed only at nonzero test values. -/
theorem band_moment_radial_area {U S V : Set E3} {R θ η t : ℝ} {χ W w s : E3 → ℝ}
    (I J : E3 → E3 → ℝ) (φ : ℝ → ℝ) (hR : 0 < R) (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hx : ∀ x ∈ U, 0 < ‖x‖) (hW : ∀ x ∈ U, 0 < W x)
    (hs : ∀ y, 0 ≤ s y)
    (hz : ∀ y ∈ V, R • y ∉ U → χ y = 0 ∧ gapBaseGradient V χ y = 0) :
    let a := fun x : E3 => R⁻¹ • x
    let u := fun x => V.indicator χ (a x)
    let e := fun x => (‖x‖/R) * V.indicator (fun y => ‖gapBaseGradient V χ y‖) (a x)
    let ψ := bandPsi φ η t
    let f := fun y => χ y * √(w y * ψ (s y))
    let Z := fun y => ‖y‖⁻¹ • bandZ V w θ y
    let L := fun y => (f y/‖y‖)^2 + (√(w y * ψ (s y)) * ‖gapBaseGradient V χ y‖)^2
    let M := bandAnnularMomentDensity W u (s ∘ a) φ η t R
    let C := fun x => (u x^2 + e x^2)*W x*ψ (s (a x))
    let T := fun x => ⟪fluxIntrinsicTensor I S x (bandZ S W θ x),bandZ S W θ x⟫
    let Y := fun x => u x^2*W x*ψ (s (a x))*T x
    (∀ x ∈ U, a x ∈ V → χ (a x) ≠ 0 ∨ gapBaseGradient V χ (a x) ≠ 0 → w (a x) = W x) →
    (∀ x ∈ U, u x ≠ 0 → let q := bandZ V w θ (a x)
      ⟪fluxIntrinsicTensor J V (a x) q,q⟫ = T x) →
    IntegrableOn (fun y => (f y/s y)^2) V μ → IntegrableOn L V μ →
    IntegrableOn (fun y => f y^2 * ⟪fluxIntrinsicTensor J V y (Z y),Z y⟫) V μ →
      (IntegrableOn M U radialMeasure ∧
        (∫ x in U, M x ∂radialMeasure) = ∫ y in V, (f y/s y)^2 ∂μ) ∧
      (IntegrableOn C U radialMeasure ∧
        (∫ x in U, C x ∂radialMeasure) = ∫ y in V, L y ∂μ) ∧
      (IntegrableOn Y U radialMeasure ∧
        (∫ x in U, Y x ∂radialMeasure) = ∫ y in V, f y^2 * ⟪fluxIntrinsicTensor J V y (Z y),Z y⟫ ∂μ) := by
  intro a u e ψ f Z L M C T Y hw hZ hM hC hY
  have hrad (x) : ‖a x‖ = ‖x‖ / R := by
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  have hsq (x) (h : x ∈ U) (h' : a x ∈ V) :
      f (a x)^2 = χ (a x)^2 * (W x * ψ (s (a x))) := by
    by_cases hn : χ (a x) = 0
    · simp [f,hn]
    unfold f
    rw [mul_pow,hw x h h' (Or.inl hn),sq_sqrt (mul_pos (hW x h) (show 0 < ψ (s (a x)) from exp_pos _)).le]
  refine ⟨band_moment_area hR hu hv hx hM ?_ ?_,
    band_moment_area hR hu hv hx hC ?_ ?_,band_moment_area hR hu hv hx hY ?_ ?_⟩
  · intro y hy h
    simp [f,(hz y hy h).1]
  · intro x h
    by_cases h' : a x ∈ V
    · change u x^2*W x*(‖x‖/R)^2*s (a x) ^ (-2:ℝ)*ψ (s (a x)) =
        (‖x‖/R)^2 * V.indicator (fun y => (f y/s y)^2) (a x)
      rw [indicator_of_mem h',div_pow (f (a x)),hsq x h h']
      unfold u
      rw [indicator_of_mem h',rpow_neg (hs (a x)),rpow_two]
      ring
    simp [M,bandAnnularMomentDensity,u,a,show R⁻¹ • x ∉ V from h']
  · intro y hy h
    simp [L,f,(hz y hy h).1,(hz y hy h).2]
  · intro x h
    have hn := hx x h
    by_cases h' : a x ∈ V
    · change C x = (‖x‖/R)^2 * V.indicator L (a x)
      unfold C u e
      rw [indicator_of_mem h',indicator_of_mem h',indicator_of_mem h']
      unfold L
      rw [div_pow (f (a x)),hsq x h h',hrad,mul_pow (√_)]
      by_cases hg : gapBaseGradient V χ (a x) = 0
      · rw [hg,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
        field_simp
        ring
      rw [hw x h h' (Or.inr hg),sq_sqrt (mul_pos (hW x h) (show 0 < ψ (s (a x)) from exp_pos _)).le]
      field_simp
    simp [C,u,e,a,show R⁻¹ • x ∉ V from h']
  · intro y hy h
    simp [f,(hz y hy h).1]
  intro x h
  have hn := hx x h
  by_cases h' : a x ∈ V
  · change Y x = (‖x‖/R)^2 * V.indicator (fun y => f y^2 * ⟪fluxIntrinsicTensor J V y (Z y),Z y⟫) (a x)
    rw [indicator_of_mem h',hsq x h h']
    have hu' : u x = χ (a x) := indicator_of_mem h' _
    by_cases hz' : u x = 0
    · simp [Y,hz',← hu']
    unfold Y Z
    rw [show ∀ (c : ℝ) (q : E3), fluxIntrinsicTensor J V (a x) (c • q) =
        c • fluxIntrinsicTensor J V (a x) q by
        intro c q; simp only [fluxIntrinsicTensor,fluxTensor,map_smul],
      real_inner_smul_left,real_inner_smul_right,hrad,hZ x h hz',hu']
    field_simp
  simp [Y,u,a,show R⁻¹ • x ∉ V from h']

/-- The transition function G measures the part of the squared cutoff
derivative beyond the bounded partition cost. Its integral is taken
with the same weight as in the iteration of the logarithmic fields.
The splitting radius is chosen after ε and η. No constant in front of the moment depends on the
size of the annular family or the cutoff threshold. -/
theorem band_moment_radial_sum {S : Set E3} {δ : ℕ → ℝ} {M θ η A B ε J : ℝ} {i : ℕ}
    {I : E3 → E3 → ℝ} {χ W G : E3 → ℝ} {F : Finset ℕ} {u e s : ℕ → E3 → ℝ} {R : ℕ → ℝ} {φ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hA : 0 < A) (hB : 0 ≤ B)
    (hε : 0 < ε) (hi : 0 < i) (hδ : 0 ≤ δ (i+1)*M)
    (hm : MeasurableSet (countCore S M δ i)) (hw : ∀ x ∈ countCore S M δ i, 0 < W x)
    (hχ : ∀ x ∈ countCore S M δ i, χ x^2 ≤ 1)
    (hpart : ∀ x ∈ countCore S M δ i, χ x^2 = ∑ n ∈ F, u n x^2)
    (hp : ∀ᵐ x ∂radialMeasure.restrict (countCore S M δ i),
      (∑ n ∈ F, e n x^2) ≤ B*χ x^2 + G x)
    (hscale : ∀ x ∈ countCore S M δ i, ∀ n ∈ F, u n x ≠ 0 ∨ e n x ≠ 0 →
      let d := relativeCurvatureRadius S x
      0 < s n x ∧ s n x ≤ A*(‖x‖/R n)*d ∧ |log d - log (s n x)| ≤ A) :
    let U := countCore S M δ i
    let d := relativeCurvatureRadius S
    let t := bandCutoff (δ (i+1)*M)/1000
    let ψ := bandPsi φ η t
    let Z := bandZ S W θ
    let P := fun x => ⟪fluxIntrinsicTensor I S x (Z x),Z x⟫
    let V := fun x => χ x^2*W x*ψ (d x)*P x
    let H := fun x => G x*W x*ψ (d x)
    let T := fun x => χ x^2 * bandMomentDensity S W φ η M δ i x
    let g := fun n => bandAnnularMomentDensity W (u n) (s n) φ η t (R n)
    let C := fun n x => (u n x^2 + e n x^2)*W x*ψ (s n x)
    let Y := fun n x => u n x^2*W x*ψ (s n x)*P x
    let L := exp (η*A)
    let D := L*(1+B)
    let r₀ := √(ε*η^2/(D*(A^2*L)))
    (∀ x ∈ U, 0 ≤ P x) → IntegrableOn W U radialMeasure → (∫ x in U, W x ∂radialMeasure) = 1 →
    IntegrableOn V U radialMeasure → IntegrableOn T U radialMeasure →
    IntegrableOn H U radialMeasure → (∫ x in U, H x ∂radialMeasure) ≤ J →
    (∀ n ∈ F, IntegrableOn (g n) U radialMeasure) →
    (∀ n ∈ F, IntegrableOn (C n) U radialMeasure) →
    (∀ n ∈ F, IntegrableOn (Y n) U radialMeasure) →
      (∑ n ∈ F, ∫ x in U, C n x ∂radialMeasure) ≤
        ε*η^2*(∑ n ∈ F, ∫ x in U, g n x ∂radialMeasure) + (D * r₀^(-η) + L*J) ∧
      (∑ n ∈ F, ∫ x in U, Y n x ∂radialMeasure) ≤ L*(∫ x in U, V x ∂radialMeasure) := by
  intro U d t ψ Z P V H T g C Y L D r₀ hP hW hw₁ hV hT hH hJ hg hC hY
  have ht : 0 < t := div_pos (exp_pos _) (by norm_num)
  have ht' : t ≤ 1 := by
    have hu : bandCutoff (δ (i+1)*M) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ)
    unfold t
    linarith only [hu]
  have hL : 0 < L := exp_pos _
  have hD : 0 < D := by unfold D; positivity
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have hcomp := band_moment_comparison hc hmon hl hr hη hi hm hw hpart
    (fun x hx n hn hu => hscale x hx n hn (Or.inl hu)) hT hg
  have hbase (x : E3) (hx : x ∈ U) :
      χ x^2*W x*ψ (d x) ≤ r₀^2*T x + r₀^(-η)*W x := by
    have hw' := hw x hx
    have hd : 0 < d x := lt_trans (exp_pos _) (hx.2.resolve_left hi.ne')
    have hr' : 0 < ‖x‖ := hx.1.2.1
    have hd' : d x ≤ 1 := (div_le_iff₀ hr').mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans (by linarith only [hr']))
    have hψ : 0 < ψ (d x) := exp_pos _
    have hid : T x = χ x^2*W x*ψ (d x)*(d x ^ (-2:ℝ)) := by
      change χ x^2*(W x*d x ^ (-2:ℝ)*ψ (d x)) = _
      ring
    rw [hid]
    rcases le_total (d x) r₀ with h|h
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [rpow_neg hd.le,rpow_two]
      have h' := (one_le_div (sq_pos_of_pos hd)).mpr (pow_le_pow_left₀ hd.le h 2)
      exact (le_mul_of_one_le_right (by positivity) h').trans_eq (by ring)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h' : ψ (d x) ≤ r₀^(-η) :=
      (band_psi_bounds hc hmon hl hr hη ht hd hd' ht').2.trans
        (rpow_le_rpow_of_nonpos hr₀ h (neg_nonpos.mpr hη.le))
    exact (mul_le_mul (mul_le_of_le_one_left hw'.le (hχ x hx)) h' hψ.le hw'.le).trans_eq
      (mul_comm _ _)
  have hpoint (x) (hx : x ∈ U) (n) (hn : n ∈ F) :
      C n x ≤ (u n x^2+e n x^2)*W x*(L*ψ (d x)) ∧
      Y n x ≤ u n x^2*W x*(L*ψ (d x))*P x := by
    by_cases h : u n x ≠ 0 ∨ e n x ≠ 0
    · obtain ⟨hs,_,hlog⟩ := hscale x hx n hn h
      have hd : 0 < d x := lt_trans (exp_pos _) (hx.2.resolve_left hi.ne')
      have h' : ψ (s n x) ≤ L*ψ (d x) := band_psi_log_ratio hc hmon hl hr hη hs hd
        (by rwa [abs_sub_comm]) t
      have hw' := hw x hx
      exact ⟨mul_le_mul_of_nonneg_left h' (by positivity),mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ u n x^2*W x)) (hP x hx)⟩
    push Not at h
    simp [C,Y,h.1,h.2]
  constructor
  · have hpt : ∀ᵐ x ∂radialMeasure.restrict U,
        (∑ n ∈ F, C n x) ≤ D*(r₀^2*T x + r₀^(-η)*W x) + L*H x := by
      filter_upwards [hp,ae_restrict_mem hm] with x h hx
      refine (Finset.sum_le_sum (s := F) (fun n hn => (hpoint x hx n hn).1)).trans ?_
      rw [← Finset.sum_mul,← Finset.sum_mul,Finset.sum_add_distrib,← hpart x hx]
      have hψ : 0 < ψ (d x) := exp_pos _
      have hw' := hw x hx
      have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add_right h (χ x^2)) hw'.le) (mul_pos hL hψ).le
      refine hu.trans ?_
      calc
        _ = D*(χ x^2*W x*ψ (d x))+L*H x := by unfold D H;ring
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (hbase x hx) hD.le) _
    rw [← integral_finsetSum F hC]
    have h₀ := hT.const_mul (r₀^2)
    have h₁ := hW.const_mul (r₀^(-η))
    have h₂ : IntegrableOn (fun x => r₀^2*T x + r₀^(-η)*W x) U radialMeasure := h₀.add h₁
    have ih := integral_mono_ae (integrable_finsetSum F hC)
      ((h₂.const_mul D).add (hH.const_mul L)) hpt
    simp only [Pi.add_apply] at ih
    rw [integral_add (h₂.const_mul D) (hH.const_mul L),
      integral_const_mul,integral_const_mul,integral_add h₀ h₁,
      integral_const_mul,integral_const_mul,hw₁,mul_one] at ih
    refine ih.trans ?_
    have hmul : D*r₀^2*(A^2*L) = ε*η^2 := by
      unfold r₀
      rw [sq_sqrt (by positivity)]
      field_simp
    have hcomp' : (∫ x in U, T x ∂radialMeasure) ≤
        A^2*L*(∑ n ∈ F, ∫ x in U, g n x ∂radialMeasure) := hcomp
    have h₃ := mul_le_mul_of_nonneg_left hcomp' (by positivity : 0 ≤ D*r₀^2)
    rw [← mul_assoc (D*r₀^2) (A^2*L),hmul] at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_left hJ hL.le]
  rw [← integral_finsetSum F hY,← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum F hY) (hV.const_mul _) hm ?_
  intro x hx
  refine (Finset.sum_le_sum (s := F) (fun n hn => (hpoint x hx n hn).2)).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← hpart x hx]
  unfold V
  ring_nf
  exact le_rfl

end RemovableSingularityLean.Weights
