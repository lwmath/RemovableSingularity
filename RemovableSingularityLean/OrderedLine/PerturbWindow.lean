/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.PerturbCrossing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Cost of shifting the entry times of the interior average

The cumulative increment at a shortened length only charges levels
whose first crossing lies between the two lengths. For each fixed
level the corresponding interval has logarithmic length `δ / θ`.
-/

public section

open Finset MeasureTheory Real Filter

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m g : ℝ → ℝ} {x θ δ t : ℝ}

/-- The logarithmic mass level at a prescribed length. -/
@[expose] noncomputable def intervalLevel (s : Finset ℝ) (m : ℝ → ℝ)
    (θ x : ℝ) (u : Bias) (t : ℝ) : ℝ :=
  -log (intervalMass s m x u t * t ^ θ)

/-- The change of the cumulative kernel when the interval is
shortened by the factor `exp (-δ / θ)`. -/
@[expose] noncomputable def levelIncrement (s : Finset ℝ) (m g : ℝ → ℝ)
    (θ δ x : ℝ) (u : Bias) (t : ℝ) : ℝ :=
  cumulative g (intervalLevel s m θ x u (t / exp (δ / θ))) -
    cumulative g (intervalLevel s m θ x u t)

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hθ : 0 < θ) (hδ : 0 ≤ δ)

include hm hx hθ hδ in
theorem intervalLevel_le_shortened (u : Bias) (ht : 0 < t) :
    intervalLevel s m θ x u t ≤ intervalLevel s m θ x u (t / exp (δ / θ)) := by
  have ht' := div_pos ht (exp_pos (δ / θ))
  have hs : t / exp (δ / θ) ≤ t :=
    div_le_self ht.le (one_le_exp_iff.mpr (div_nonneg hδ hθ.le))
  have hp := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht'.le)
  exact neg_le_neg (log_le_log (mul_pos hp (rpow_pos_of_pos ht' _))
    (mul_le_mul (monotone_intervalMass hm x u hs) (rpow_le_rpow ht'.le hs hθ.le)
      (rpow_nonneg ht'.le _) ((hm x hx).le.trans (mass_le_intervalMass hm hx u ht.le))))

private theorem integral_level_section {r : ℝ} (hr : 0 < r)
    (hθ : 0 < θ) (hδ : 0 ≤ δ) (a : ℝ) :
    let f := (Set.Ico r (exp (δ / θ) * r)).indicator (fun z => θ / z * a)
    Integrable f ∧ (∫ z, f z) = δ * a := by
  intro f
  have hp := mul_pos (exp_pos (δ / θ)) hr
  have h := le_mul_of_one_le_left hr.le (one_le_exp_iff.mpr (div_nonneg hδ hθ.le))
  have hc : ContinuousOn (fun z => θ / z * a) (Set.Icc r (exp (δ / θ) * r)) :=
    (continuous_const.continuousOn.div continuousOn_id (fun z (hz : z ∈ Set.Icc r (exp (δ / θ) * r)) =>
      (hr.trans_le hz.1).ne')).mul continuous_const.continuousOn
  unfold f
  rw [integrable_indicator_iff measurableSet_Ico, integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, integral_mul_const]
  refine ⟨hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self, ?_⟩
  simp_rw [div_eq_mul_inv θ]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le h, integral_inv_of_pos hr hp,
    mul_div_cancel_right₀ _ hr.ne', log_exp, mul_div_cancel₀ _ hθ.ne']

include hm hx hθ hδ in
/-- Uniform in the bias and in either choice of truncation. -/
theorem integral_levelIncrement_le (u : Bias) (T : WithTop ℝ)
    (hg : Measurable g) (hi : Integrable g) (hp : ∀ v, 0 ≤ g v) :
    let f := fun t => θ / t * levelIncrement s m g θ δ x u t
    IntegrableOn f (lengthRange T) ∧ (∫ t in lengthRange T, f t) ≤ δ * ∫ v, g v := by
  intro f
  let R := firstCrossing hm hx hθ u
  let B := exp (δ / θ)
  let F := fun p : ℝ × ℝ =>
    (Set.Ico (R p.1) (B * R p.1)).indicator (fun z => θ / z * g p.1) p.2
  have hr (v : ℝ) : 0 < R v := firstCrossing_pos hm hx hθ u v
  have hR : Measurable (fun p : ℝ × ℝ => R p.1) :=
    (measurable_firstCrossing hm hx hθ).comp (measurable_const.prodMk measurable_fst)
  have hF : Measurable F := by
    unfold F
    simp only [Set.indicator, Set.mem_Ico]
    exact Measurable.ite ((measurableSet_le hR measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.mul hR)))
      ((measurable_const.div measurable_snd).mul (hg.comp measurable_fst)) measurable_const
  have hpos (p : ℝ × ℝ) : 0 ≤ F p :=
    Set.indicator_nonneg (fun z (hz : z ∈ Set.Ico (R p.1) (B * R p.1)) =>
      mul_nonneg (div_nonneg hθ.le ((hr p.1).le.trans hz.1)) (hp p.1)) _
  have hsec (v : ℝ) : Integrable (fun t => F (v, t)) ∧ (∫ t, F (v, t)) = δ * g v :=
    integral_level_section (hr v) hθ hδ (g v)
  have hI : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun v => (hsec v).1, ?_⟩
    refine (hi.const_mul δ).congr (Eventually.of_forall fun v => ?_)
    simp only [Real.norm_of_nonneg (hpos _), (hsec v).2]
  let G := fun t => ∫ v, F (v, t)
  have hG : Integrable G := hI.integral_prod_right
  have he (t : ℝ) (ht : 0 < t) : G t = f t := by
    let a := intervalLevel s m θ x u t
    let b := intervalLevel s m θ x u (t / B)
    have hab : a ≤ b := intervalLevel_le_shortened hm hx hθ hδ u ht
    have hh : (fun v => F (v, t)) = (Set.Ico a b).indicator (fun v => θ / t * g v) := by
      funext v
      have h₁ : R v ≤ t ↔ a ≤ v := firstCrossing_le_iff_neg_log_le hm hx hθ u v ht
      have h₂ : t < B * R v ↔ v < b := by
        rw [← div_lt_iff₀' (show 0 < B from exp_pos _), ← not_le, ← not_le (a := b)]
        exact not_congr (firstCrossing_le_iff_neg_log_le hm hx hθ u v (div_pos ht (exp_pos _)))
      simp only [F, Set.indicator, Set.mem_Ico, h₁, h₂]
    unfold G f levelIncrement
    rw [hh, integral_indicator measurableSet_Ico, integral_const_mul, integral_Ico_eq_integral_Ioc]
    change θ / t * _ = θ / t * (cumulative g b - cumulative g a)
    rw [cumulative, ← Set.Iic_union_Ioc_eq_Iic hab, setIntegral_union
      (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
      cumulative, add_sub_cancel_left]
  refine ⟨hG.integrableOn.congr_fun (fun t ht => he t ht.1) (measurableSet_lengthRange _), ?_⟩
  rw [setIntegral_congr_fun (measurableSet_lengthRange T) (show Set.EqOn f G _ from
    fun t ht => (he t ht.1).symm)]
  refine (setIntegral_le_integral hG (Eventually.of_forall fun t =>
    integral_nonneg (fun v => hpos (v, t)))).trans_eq ?_
  unfold G
  rw [← integral_prod_symm _ hI, integral_prod _ hI]
  simp_rw [fun v => (hsec v).2, integral_const_mul]

end RemovableSingularityLean.OrderedLine
