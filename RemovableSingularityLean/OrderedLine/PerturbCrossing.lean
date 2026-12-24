/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightComparison
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Perturbations of the logarithmic average

Two configurations are indexed by the same finite set of labels. If
their masses and distances change by at most `δ` on the log scale,
dilating the old crossing length by `exp (δ / θ)` admits at least
the same labels and compensates for every loss of mass. This argument
applies through collisions of entry times and at the finite cutoff.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {ι : Type*} {s : Finset ι} {i : ι} {p q : ι → ℝ} {m n k : ℝ → ℝ}
  {δ θ L J β : ℝ} {T : WithTop ℝ}

theorem le_exp_mul_of_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : log a - log b ≤ δ) : a ≤ exp δ * b := by
  rw [← log_le_log_iff ha (mul_pos (exp_pos _) hb), log_mul (exp_pos _).ne' hb.ne', log_exp]
  exact sub_le_iff_le_add.mp h

/-- An atom on the same side of both centers cannot enter later
than the dilation dictated by the change of distance. -/
theorem entryTime_le_exp_mul_of_side {x y x' y' : ℝ}
    (hne : y ≠ x) (hne' : y' ≠ x') (hside : x < y ↔ x' < y')
    (hd : log |y' - x'| - log |y - x| ≤ δ) (u : Bias) :
    entryTime x' y' u ≤ exp δ * entryTime x y u := by
  have h := le_exp_mul_of_log_sub_le (abs_pos.mpr (sub_ne_zero.mpr hne'))
    (abs_pos.mpr (sub_ne_zero.mpr hne)) hd
  rw [entryTime, entryTime]
  by_cases hxy : x < y
  · have hxy' := hside.mp hxy
    rw [ite_eq_left hxy', ite_eq_left hxy, ← mul_div_assoc]
    rw [abs_of_pos (sub_pos.mpr hxy'), abs_of_pos (sub_pos.mpr hxy)] at h
    exact div_le_div_of_nonneg_right h (sub_pos.mpr (bias_lt_one u)).le
  · have hxy' := mt hside.mpr hxy
    rw [ite_eq_right hxy', ite_eq_right hxy, ← mul_div_assoc]
    rw [abs_sub_comm y' x', abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hxy')),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hxy))] at h
    exact div_le_div_of_nonneg_right h (bias_pos u).le

variable (hi : i ∈ s) (hp : Set.InjOn p s) (hq : Set.InjOn q s)
  (hm : ∀ z ∈ s.image p, 0 < m z) (hn : ∀ z ∈ s.image q, 0 < n z)
  (hθ : 0 < θ) (hθ' : θ ≤ 1) (hδ : 0 ≤ δ)
  (hside : ∀ j ∈ s, p i < p j ↔ q i < q j)

include hi hp hq hθ hθ' hδ hside in
theorem entryTime_le_perturbed (hd : ∀ j ∈ s, j ≠ i →
    log |q j - q i| - log |p j - p i| ≤ δ) (u : Bias) (j : ι) (hj : j ∈ s) :
    entryTime (q i) (q j) u ≤ exp (δ / θ) * entryTime (p i) (p j) u := by
  by_cases h : j = i
  · rw [h, entryTime_self, entryTime_self, mul_zero]
  have hne : p j ≠ p i := fun e => h (hp hj hi e)
  have hne' : q j ≠ q i := fun e => h (hq hj hi e)
  have he : δ ≤ δ / θ := (le_div_iff₀ hθ).mpr (mul_le_of_le_one_right hδ hθ')
  exact entryTime_le_exp_mul_of_side hne hne' (hside j hj) ((hd j hj h).trans he) u

include hi hp hq hm hn hθ hθ' hδ hside in
/-- Inclusion of the old labels in the new closed interval gives
a weighted mass comparison after dilation. -/
theorem intervalMass_le_perturbed
    (hw : ∀ j ∈ s, log (m (p j)) - log (n (q j)) ≤ δ)
    (hd : ∀ j ∈ s, j ≠ i → log |q j - q i| - log |p j - p i| ≤ δ)
    (u : Bias) {t : ℝ} (ht : 0 ≤ t) :
    intervalMass (s.image p) m (p i) u t ≤
      exp δ * intervalMass (s.image q) n (q i) u (exp (δ / θ) * t) := by
  rw [intervalMass_eq_sum_entries _ _ _ _ ht,
    intervalMass_eq_sum_entries _ _ _ _ (mul_nonneg (exp_pos _).le ht),
    sum_filter, sum_filter, sum_image hp, sum_image hq, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hnj := hn _ (mem_image_of_mem q hj)
  by_cases h : entryTime (p i) (p j) u ≤ t
  · have h' := (entryTime_le_perturbed hi hp hq hθ hθ' hδ hside hd u j hj).trans
      (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    rw [ite_eq_left h, ite_eq_left h']
    exact le_exp_mul_of_log_sub_le (hm _ (mem_image_of_mem p hj)) hnj (hw j hj)
  · rw [ite_eq_right h]
    exact mul_nonneg (exp_pos _).le (ite_nonneg hnj.le le_rfl)

include hi hp hq hm hn hθ hθ' hδ hside in
theorem log_firstCrossing_perturb_one
    (hw : ∀ j ∈ s, log (m (p j)) - log (n (q j)) ≤ δ)
    (hd : ∀ j ∈ s, j ≠ i → log |q j - q i| - log |p j - p i| ≤ δ)
    (u : Bias) (v : ℝ) :
    log (firstCrossing hn (mem_image_of_mem q hi) hθ u v) -
      log (firstCrossing hm (mem_image_of_mem p hi) hθ u v) ≤ δ / θ := by
  let t := firstCrossing hm (mem_image_of_mem p hi) hθ u v
  have ht := (firstCrossing_isLeast hm (mem_image_of_mem p hi) hθ u v).1
  have hc : firstCrossing hn (mem_image_of_mem q hi) hθ u v ≤ exp (δ / θ) * t := by
    refine (firstCrossing_le_iff hn (mem_image_of_mem q hi) hθ _ _ _).mpr
      ⟨mul_pos (exp_pos _) ht.1, ht.2.trans ?_⟩
    rw [mul_rpow (exp_pos _).le ht.1.le, ← exp_mul, div_mul_cancel₀ _ hθ.ne', mul_left_comm,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (intervalMass_le_perturbed hi hp hq hm hn hθ hθ' hδ hside hw hd u ht.1.le)
      (rpow_nonneg ht.1.le _)
  have h := log_le_log (firstCrossing_pos hn (mem_image_of_mem q hi) hθ u v) hc
  rw [log_mul (exp_pos _).ne' ht.1.ne', log_exp] at h
  exact sub_le_iff_le_add.mpr h

variable (hw : ∀ j ∈ s, |log (m (p j)) - log (n (q j))| ≤ δ)
  (hd : ∀ j ∈ s, j ≠ i → |log |p j - p i| - log (|q j - q i|)| ≤ δ)

include hi hp hq hm hn hθ hθ' hδ hside hw hd in
theorem log_firstCrossing_perturb (u : Bias) (v : ℝ) :
    |log (firstCrossing hm (mem_image_of_mem p hi) hθ u v) -
      log (firstCrossing hn (mem_image_of_mem q hi) hθ u v)| ≤ δ / θ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact log_firstCrossing_perturb_one hi hq hp hn hm hθ hθ' hδ
      (fun j hj => (hside j hj).symm) (fun j hj => (abs_sub_le_iff.mp (hw j hj)).2)
      (fun j hj h => (abs_sub_le_iff.mp (hd j hj h)).1) u v
  · exact log_firstCrossing_perturb_one hi hp hq hm hn hθ hθ' hδ hside
      (fun j hj => (abs_sub_le_iff.mp (hw j hj)).1)
      (fun j hj h => (abs_sub_le_iff.mp (hd j hj h)).2) u v

variable (hT : 0 < T) (hk : Continuous k)
  (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
  (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)

include hi hp hq hm hn hθ hθ' hδ hside hw hd hT hk hs hk₀ hone in
/-- Uniform two-configuration comparison for the actual average `Φ`. -/
theorem logAverage_perturb :
    |logAverage hm (mem_image_of_mem p hi) hθ hT hk hs -
      logAverage hn (mem_image_of_mem q hi) hθ hT hk hs| ≤ δ := by
  let F := fun z : Bias × ℝ =>
    θ * (k z.2 * log (capLength T (firstCrossing hm (mem_image_of_mem p hi) hθ z.1 z.2)))
  let G := fun z : Bias × ℝ =>
    θ * (k z.2 * log (capLength T (firstCrossing hn (mem_image_of_mem q hi) hθ z.1 z.2)))
  have hf : Integrable F (biasMeasure.prod volume) :=
    (integrable_log_firstCrossing hm (mem_image_of_mem p hi) hθ hT hk hs).const_mul θ
  have hg : Integrable G (biasMeasure.prod volume) :=
    (integrable_log_firstCrossing hn (mem_image_of_mem q hi) hθ hT hk hs).const_mul θ
  have hki : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have he : Integrable (fun z : Bias × ℝ => k z.2 * δ) (biasMeasure.prod volume) :=
    (hki.mul_const δ).comp_snd biasMeasure
  have he' : (∫ z : Bias × ℝ, k z.2 * δ ∂biasMeasure.prod volume) = δ := by
    rw [integral_prod _ he]
    simp only [integral_mul_const, hone, one_mul, integral_const, probReal_univ, one_smul]
  have h : |∫ z, F z - G z ∂biasMeasure.prod volume| ≤ δ := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (hf.sub hg).abs he ?_).trans_eq he')
    intro z
    change |F z - G z| ≤ k z.2 * δ
    have hc := (log_capLength_contraction hT
      (firstCrossing_pos hm (mem_image_of_mem p hi) hθ z.1 z.2)
      (firstCrossing_pos hn (mem_image_of_mem q hi) hθ z.1 z.2)).trans
        (log_firstCrossing_perturb hi hp hq hm hn hθ hθ' hδ hside hw hd z.1 z.2)
    unfold F G
    rw [← mul_sub, ← mul_sub, mul_left_comm, abs_mul, abs_mul,
      abs_of_nonneg (hk₀ z.2), abs_of_pos hθ]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc hθ.le).trans ?_) (hk₀ z.2)
    rw [mul_div_cancel₀ _ hθ.ne']
  rw [integral_sub hf hg, integral_prod _ hf, integral_prod _ hg] at h
  unfold F G at h
  simp_rw [integral_const_mul] at h
  rw [logAverage, logAverage, add_sub_add_left_eq_sub]
  exact h

/-- Along a path with logarithmic speeds bounded by `β`, the
logarithmic average is `β`-Lipschitz. The side condition suffices
for this estimate, regardless of the ordering on each side. -/
theorem logAverage_path_le
    {D : Set ℝ} (hD : Convex ℝ D) {P : ℝ → ι → ℝ} {M : ℝ → ℝ → ℝ}
    (hi : i ∈ s) (hP : ∀ t ∈ D, Set.InjOn (P t) s)
    (hM : ∀ t ∈ D, ∀ z ∈ s.image (P t), 0 < M t z)
    (hside : ∀ a ∈ D, ∀ b ∈ D, ∀ j ∈ s, P a i < P a j ↔ P b i < P b j)
    (hβ : 0 ≤ β)
    (hmass : ∀ j ∈ s, DifferentiableOn ℝ (fun t => log (M t (P t j))) D ∧
      ∀ t ∈ D, |derivWithin (fun t => log (M t (P t j))) D t| ≤ β)
    (hdist : ∀ j ∈ s, j ≠ i →
      DifferentiableOn ℝ (fun t => log |P t j - P t i|) D ∧
      ∀ t ∈ D, |derivWithin (fun t => log |P t j - P t i|) D t| ≤ β)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) :
    |logAverage (hM a ha) (mem_image_of_mem (P a) hi) hθ hT hk hs -
      logAverage (hM b hb) (mem_image_of_mem (P b) hi) hθ hT hk hs| ≤ β * |a - b| := by
  have he {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f D ∧
      ∀ t ∈ D, |derivWithin f D t| ≤ β) : |f a - f b| ≤ β * |a - b| := by
    have h := hD.norm_image_sub_le_of_norm_derivWithin_le hf.1
      (C := β) (fun t ht => by rw [Real.norm_eq_abs]; exact hf.2 t ht) hb ha
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact logAverage_perturb hi (hP a ha) (hP b hb) (hM a ha) (hM b hb) hθ hθ'
    (mul_nonneg hβ (abs_nonneg _)) (hside a ha b hb)
    (fun j hj => he (hmass j hj)) (fun j hj h => he (hdist j hj h))
    hT hk hs hk₀ hone

end RemovableSingularityLean.OrderedLine
