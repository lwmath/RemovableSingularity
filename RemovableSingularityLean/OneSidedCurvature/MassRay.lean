/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassInterval
public import RemovableSingularityLean.OneSidedCurvature.MassSmallValue
public import RemovableSingularityLean.OneSidedCurvature.MassLargeValue
import RemovableSingularityLean.LocalGeometry.PolarBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted estimate on a minimizing polar ray

§4. The length bound T can be taken to be twice the covering
scale. The interval supplied by the Jacobi equation works for both sizes
of the angular density and can extend beyond the evaluation point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry

/-- The constant is uniform in the ray, its length, the upper curvature bound
and the curvature scale of the center. Only the core needs two-sided control
of the norm of the second fundamental form. -/
theorem mass_ray (s c : ℝ) (hs : 2 < s) (hc : 0 < c) (hc' : c ≤ 1 / 4) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K j d κ w g : ℝ → ℝ) (C T R Q : ℝ),
      j 0 = 0 → d 0 = 1 →
      (∀ u ∈ Icc 0 R, HasDerivAt j (d u) u) →
      (∀ u ∈ Icc 0 R, HasDerivAt d (-K u * j u) u) →
      ContinuousOn K (Icc 0 R) → ContinuousOn κ (Icc 0 R) →
      0 ≤ C → (∀ u ∈ Icc 0 R, K u ≤ C) →
      (∀ u ∈ Icc 0 R, |K u| ≤ κ u ^ 2) → (∀ u ∈ Icc 0 R, 0 ≤ κ u) →
      C * R ^ 2 ≤ 1 / 8 → R ≤ T → 0 < Q → 1 ≤ Q * T → c / Q ≤ R →
      (∀ u ∈ Icc 0 (c / Q), Q / 2 ≤ κ u ∧ κ u ≤ 2 * Q) →
      ContinuousOn g (Icc 0 R) → (∀ u ∈ Icc 0 R, HasDerivAt w (g u) u) →
      ∀ r ∈ Ioc 0 R, |w r| ^ s * j r ≤ D * T ^ (s - 1) *
        ∫ u in Ioc 0 R, (κ u ^ s * |w u| ^ s + |g u| ^ s) * j u := by
  obtain ⟨A,hA,hsmall⟩ := mass_small_value s hs
  obtain ⟨B,hB,hlarge⟩ := mass_large_value s hs
  refine ⟨32 * max A B / c ^ 2, by positivity, ?_⟩
  intro K j d κ w g C T R Q hj hd hj' hd' hk hκ hC hK hgauss hκ₀ hshort hT hq hqt hcore
    hbase hg hw r hr
  have ht := hr.1.trans_le (hr.2.trans hT)
  have hs₀ : 0 ≤ s := zero_le_two.trans hs.le
  have hsub : Icc (0 : ℝ) (c / Q) ⊆ Icc 0 R := Icc_subset_Icc_right hcore
  have hbase' (u) (hu : u ∈ Icc 0 (c / Q)) : Q / 2 ≤ κ u ∧ j u ≤ 2 * u := by
    refine ⟨(hbase u hu).1, ?_⟩
    rcases hu.1.eq_or_lt with he | hp
    · rw [← he,hj,mul_zero]
    have hb (v) (hv : v ∈ Icc 0 (c / Q)) : |K v| ≤ (2 * Q) ^ 2 :=
      (hgauss v (hsub hv)).trans ((sq_le_sq₀ (hκ₀ v (hsub hv)) (by positivity)).mpr
        (hbase v hv).2)
    have hx : (2 * Q) ^ 2 * u ^ 2 ≤ 1 / 2 := by
      have hh := ((le_div_iff₀ hq).mp hu.2).trans hc'
      nlinarith only [mul_pos hp hq, hh,
        mul_nonneg (mul_pos hp hq).le (sub_nonneg.mpr hh)]
    have he := abs_polar_jacobi_div_sub_one_le hj hd (fun v hv => hj' v (hsub hv))
      (fun v hv => hd' v (hsub hv)) hb ⟨hp,hu.2⟩ hx
    apply (div_le_iff₀ hp).mp
    linarith only [(abs_le.mp he).2,hx]
  obtain ⟨L,a,b,hL,ha,hab,hb,har,hjT,hjL,hmass,hcurv⟩ :=
    mass_interval hj hd hj' hd' hk hκ hC hK
      (fun u hu => (neg_le_abs _).trans (hgauss u hu)) hshort hT hc (by linarith)
      hq hqt hcore hbase' hr
  have hlow := mass_jacobi_lower hj hd hj' hd' hC hK hshort
  have hj₀ (u) (hu : u ∈ Icc 0 R) : 0 ≤ j u :=
    (div_nonneg hu.1 zero_le_two).trans (hlow u hu)
  have hcj : ContinuousOn j (Icc 0 R) := fun u hu => (hj' u hu).continuousAt.continuousWithinAt
  have hcw : ContinuousOn w (Icc 0 R) := fun u hu => (hw u hu).continuousAt.continuousWithinAt
  let f := fun u => κ u ^ s * |w u| ^ s * j u
  let p := fun u => |g u| ^ s * j u
  have hf : IntegrableOn f (Ioc 0 R) :=
    (((hκ.rpow_const (fun _ _ => Or.inr hs₀)).mul
      (hcw.abs.rpow_const (fun _ _ => Or.inr hs₀))).mul hcj).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hp : IntegrableOn p (Ioc 0 R) :=
    ((hg.abs.rpow_const (fun _ _ => Or.inr hs₀)).mul hcj).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hf₀ : 0 ≤ ∫ u in Ioc 0 R, f u :=
    setIntegral_nonneg measurableSet_Ioc fun u hu =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hκ₀ u (Ioc_subset_Icc_self hu)) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (hj₀ u (Ioc_subset_Icc_self hu))
  have hp₀ : 0 ≤ ∫ u in Ioc 0 R, p u :=
    setIntegral_nonneg measurableSet_Ioc fun u hu =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hj₀ u (Ioc_subset_Icc_self hu))
  let E := (∫ u in Ioc 0 R, f u) + ∫ u in Ioc 0 R, p u
  have hm : 0 < max A B * T ^ (s - 2) := by positivity
  have hh : L * |w r| ^ s ≤ max A B * T ^ (s - 2) * E := by
    by_cases h : ∃ v ∈ Icc a b, |w v| ≤ |w r| / 2
    · obtain ⟨v,hv,hv'⟩ := h
      exact (hsmall j w g a b r v L R T ha hab.le hb ⟨har,hr.2⟩ hv hT hL hcj hg hw hj₀
        hjL hv').trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg ht.le _)) (le_add_of_nonneg_left hf₀) hp₀ hm.le)
    exact (hlarge j κ w a b r L R T ha hab hb ht hL hcj hκ hcw
      (fun u hu => ⟨hj₀ u hu,hκ₀ u hu⟩)
      (fun u hu => le_of_not_ge fun h' => h ⟨u,hu,h'⟩) hmass hcurv).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _))
        (le_add_of_nonneg_right hp₀) hf₀ hm.le)
  have he : (∫ u in Ioc 0 R, (κ u ^ s * |w u| ^ s + |g u| ^ s) * j u) = E := by
    simp_rw [add_mul]
    exact integral_add hf hp
  rw [he]
  calc
    _ ≤ 32 * T / c ^ 2 * (L * |w r| ^ s) := by
      have h := (le_div_iff₀ (by positivity : 0 < c ^ 2)).mpr
        (show j r * c ^ 2 ≤ 32 * L * T by linarith only [hjT])
      exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg (w r)) s)).trans
        (le_of_eq (by ring))
    _ ≤ 32 * T / c ^ 2 * (max A B * T ^ (s - 2) * E) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      rw [show s - 1 = (s - 2) + 1 by ring, Real.rpow_add_one ht.ne']
      ring

end RemovableSingularityLean.OneSidedCurvature
