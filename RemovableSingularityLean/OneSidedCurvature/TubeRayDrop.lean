/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRayYoung
import RemovableSingularityLean.OneSidedCurvature.TubeRayLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging the drop in height to the tilt energy

§4. On the final low arc, the constant and logarithmic
errors in the Young estimate cost at most three quarters of the drop.
The remaining term gives the required bound for the Jacobi slope.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


theorem tube_ray_drop {H g j f : ℝ → ℝ} {v s t R η L : ℝ}
    (ht : 0 < t) (hR : 2 ≤ R) (hv : v + t ≤ s) (hs : s - v ≤ R * t)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : η * Real.log R ≤ 1) (hL : 0 < L)
    (hdrop : t ≤ H (v + t / 2) - H s)
    (hg : ContinuousOn g (Icc (v + t / 2) s))
    (hf : ContinuousOn f (Icc (v + t / 2) s))
    (hj : ContinuousOn j (Icc (v + t / 2) s))
    (hd : ∀ u ∈ Icc (v + t / 2) s, HasDerivAt H (g u) u)
    (hb : ∀ u ∈ Icc (v + t / 2) s, 0 ≤ f u ∧ -g u ≤ 2 * f u ∧ L * (u - v) / 8 ≤ j u) :
    L ≤ 512 * Real.exp 1 * (1 + Real.log R) *
      ∫ u in Ioc (v + t / 2) s, f u ^ (2 + η) / t ^ 2 * j u := by
  let a := v + t / 2
  let z := 1 + Real.log R
  let Q := fun u => f u ^ (2 + η) * j u
  let C := 128 * Real.exp 1 * z / (L * t)
  have hr : 0 < R := by linarith
  have haz : a ≤ s := by unfold a; linarith
  have hz : 0 < z := add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by linarith))
  have he := hη.1
  obtain ⟨hlog,hlog'⟩ := tube_ray_log ht hR hv hs
  have hQ : IntegrableOn Q (Ioc a s) :=
    ((hf.rpow_const (fun _ _ => Or.inr (by positivity : 0 ≤ 2 + η))).mul hj).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have h₁ : IntegrableOn (fun _ : ℝ => 1 / (2 * R)) (Ioc a s) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₂ := hlog.const_mul (t / (4 * z))
  have h₃ := hQ.const_mul C
  have h₄ : IntegrableOn g (Ioc a s) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hineq : (∫ u in Ioc a s, -g u) ≤ ∫ u in Ioc a s,
      (1 / (2 * R) + t / (4 * z) * (u - v)⁻¹) + C * Q u := by
    refine setIntegral_mono_on h₄.neg ((h₁.add h₂).add h₃) measurableSet_Ioc ?_
    intro u hu
    obtain ⟨hfn,hgn,hjn⟩ := hb u (Ioc_subset_Icc_self hu)
    have hx : 0 < u - v := by unfold a at hu; linarith only [hu.1,ht]
    exact hgn.trans (tube_ray_young hR ht hη hsmall hL hz hx hjn hfn)
  have hft : (∫ u in Ioc a s, -g u) = H a - H s := by
    rw [integral_neg,← intervalIntegral.integral_of_le haz,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hd u (by rwa [uIcc_of_le haz] at hu)) (hg.intervalIntegrable_of_Icc haz)]
    ring
  have ha : (∫ _ in Ioc a s, 1 / (2 * R)) ≤ t / 2 := by
    rw [← intervalIntegral.integral_of_le haz,intervalIntegral.integral_const,smul_eq_mul]
    unfold a
    field_simp
    linarith only [ht,hs]
  have hb' : t / (4 * z) * (∫ u in Ioc a s, (u - v)⁻¹) ≤ t / 4 :=
    (mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ t / (4 * z))).trans_eq
      (by change t / (4 * z) * z = _; field_simp)
  have h₅ : IntegrableOn (fun u => 1 / (2 * R) + t / (4 * z) * (u - v)⁻¹) (Ioc a s) :=
    h₁.add h₂
  rw [hft,integral_add h₅ h₃,integral_add h₁ h₂,integral_const_mul (t / (4 * z)),
    integral_const_mul C] at hineq
  have hc : t / 4 ≤ C * ∫ u in Ioc a s, Q u := by
    change t ≤ H a - H s at hdrop
    linarith only [hineq,hdrop,ha,hb']
  have heq : (∫ u in Ioc a s, f u ^ (2 + η) / t ^ 2 * j u) =
      (∫ u in Ioc a s, Q u) / t ^ 2 := by
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by unfold Q; ring)
  rw [heq]
  change L ≤ 512 * Real.exp 1 * z * _
  unfold C at hc
  field_simp at hc ⊢
  linarith only [hc]


end RemovableSingularityLean.OneSidedCurvature
