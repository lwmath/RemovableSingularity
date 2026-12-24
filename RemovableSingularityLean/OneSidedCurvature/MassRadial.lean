/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassRay
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Integrate the ray estimate without regularity at a cut point

§4. Every evaluation point needs only a closed subsegment containing
the core and ending in the cell. This treats open and closed outer ends
uniformly. The weight on the right can use the full gradient.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory Filter
open scoped ENNReal

theorem mass_radial (s c : ℝ) (hs : 2 < s) (hc : 0 < c) (hc' : c ≤ 1 / 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ (T : ℝ) (I : Set ℝ) (j w : ℝ → ℝ) (G : ℝ → ℝ≥0∞),
      0 < T → (∀ r ∈ I, ∃ (R Q C : ℝ) (K d κ g : ℝ → ℝ), r ∈ Ioc 0 R ∧ Ioc 0 R ⊆ I ∧
      j 0 = 0 ∧ d 0 = 1 ∧
      (∀ u ∈ Icc 0 R, HasDerivAt j (d u) u) ∧
      (∀ u ∈ Icc 0 R, HasDerivAt d (-K u * j u) u) ∧
      ContinuousOn K (Icc 0 R) ∧ ContinuousOn κ (Icc 0 R) ∧
      0 ≤ C ∧ (∀ u ∈ Icc 0 R, K u ≤ C) ∧
      (∀ u ∈ Icc 0 R, |K u| ≤ κ u ^ 2) ∧ (∀ u ∈ Icc 0 R, 0 ≤ κ u) ∧
      C * R ^ 2 ≤ 1 / 8 ∧ R ≤ T ∧ 0 < Q ∧ 1 ≤ Q * T ∧ c / Q ≤ R ∧
      (∀ u ∈ Icc 0 (c / Q), Q / 2 ≤ κ u ∧ κ u ≤ 2 * Q) ∧
      ContinuousOn g (Icc 0 R) ∧ (∀ u ∈ Icc 0 R, HasDerivAt w (g u) u) ∧
      ∀ u ∈ Ioc 0 R, ENNReal.ofReal (κ u ^ s * |w u| ^ s + |g u| ^ s) ≤ G u) →
      (∫⁻ u in I, ENNReal.ofReal (|w u| ^ s) * ENNReal.ofReal (j u)) ≤
        ENNReal.ofReal (D * T ^ s) * ∫⁻ u in I, G u * ENNReal.ofReal (j u) := by
  obtain ⟨D,hD,hray⟩ := mass_ray s c hs hc hc'
  refine ⟨D,hD,?_⟩
  intro T I j w G ht h
  let E := ∫⁻ u in I, G u * ENNReal.ofReal (j u)
  have hsub : I ⊆ Ioc 0 T := by
    intro r hr
    obtain ⟨R,_,_,_,_,_,_,hr',_,_,_,_,_,_,_,_,_,_,_,_,hT,_⟩ := h r hr
    exact ⟨hr'.1,hr'.2.trans hT⟩
  have hb (r) (hr : r ∈ I) : ENNReal.ofReal (|w r| ^ s) * ENNReal.ofReal (j r) ≤
      ENNReal.ofReal (D * T ^ (s - 1)) * E := by
    obtain ⟨R,Q,C,K,d,κ,g,hr',hi,hj,hd,hj',hd',hk,hκ,hC,hK,hgauss,hκ₀,hshort,hT,hq,hqt,
      hcore,hbase,hg,hw,hG⟩ := h r hr
    have hs₀ : 0 ≤ s := zero_le_two.trans hs.le
    let f := fun u => κ u ^ s * |w u| ^ s + |g u| ^ s
    have hcj : ContinuousOn j (Icc 0 R) := fun u hu => (hj' u hu).continuousAt.continuousWithinAt
    have hcw : ContinuousOn w (Icc 0 R) := fun u hu => (hw u hu).continuousAt.continuousWithinAt
    have hf : ContinuousOn f (Icc 0 R) :=
      ((hκ.rpow_const (fun _ _ => Or.inr hs₀)).mul
        (hcw.abs.rpow_const (fun _ _ => Or.inr hs₀))).add
        (hg.abs.rpow_const (fun _ _ => Or.inr hs₀))
    have hf₀ (u) (hu : u ∈ Ioc 0 R) : 0 ≤ f u := by
      have := hκ₀ u (Ioc_subset_Icc_self hu)
      unfold f
      positivity
    have hj₀ (u) (hu : u ∈ Ioc 0 R) : 0 ≤ j u :=
      (div_nonneg hu.1.le zero_le_two).trans
        (mass_jacobi_lower hj hd hj' hd' hC hK hshort u (Ioc_subset_Icc_self hu))
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun u => f u * j u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (hf₀ u hu) (hj₀ u hu)
    have hfi : IntegrableOn (fun u => f u * j u) (Ioc 0 R) :=
      (hf.mul hcj).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
    refine (ENNReal.ofReal_le_ofReal (hray K j d κ w g C T R Q hj hd hj' hd' hk hκ hC hK
      hgauss hκ₀ hshort hT hq hqt hcore hbase hg hw r hr')).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * T ^ (s - 1))]
    refine mul_le_mul_right ?_ _
    change ENNReal.ofReal (∫ u in Ioc 0 R, f u * j u) ≤ E
    rw [ofReal_integral_eq_lintegral_ofReal hfi hnn]
    refine le_trans ?_ (lintegral_mono_set (f := fun u => G u * ENNReal.ofReal (j u)) hi)
    refine setLIntegral_mono' measurableSet_Ioc ?_
    intro u hu
    rw [ENNReal.ofReal_mul (hf₀ u hu)]
    exact mul_le_mul_left (hG u hu) _
  refine (setLIntegral_mono measurable_const hb).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
  rw [Real.volume_Ioc,sub_zero,mul_right_comm,← ENNReal.ofReal_mul (by positivity :
    0 ≤ D * T ^ (s - 1)),mul_assoc,← Real.rpow_add_one ht.ne',sub_add_cancel]

end RemovableSingularityLean.OneSidedCurvature
