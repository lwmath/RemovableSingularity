/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import RemovableSingularityLean.OrderedLine.OperatorBounds
public import RemovableSingularityLean.OrderedLine.Quadratic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing kernels in the atomic interior operator

The appendix. Removing the finitely many entry times leaves an injective
change of variable with absolute derivative `θ / t`. This gives the kernel
bound even for the noncompact upper envelope.
-/

public section

open Finset MeasureTheory Real Filter Topology

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x θ : ℝ}
variable (hm : ∀ y ∈ s, 0 < m y) (hx : x ∈ s) (hθ : 0 < θ)

private theorem eventually_intervalMass_eq (s : Finset ℝ) (m : ℝ → ℝ) (x : ℝ)
    (u : Bias) {t : ℝ} (ht : 0 < t) (hn : ∀ y ∈ s, entryTime x y u ≠ t) :
    ∀ᶠ r in 𝓝 t, intervalMass s m x u r = intervalMass s m x u t := by
  have he : ∀ᶠ r in 𝓝 t, ∀ y ∈ s, entryTime x y u ≤ r ↔ entryTime x y u ≤ t := by
    refine (eventually_all_finset s).mpr fun y hy => ?_
    rcases (hn y hy).lt_or_gt with h | h
    · exact (eventually_gt_nhds h).mono fun _ hr => iff_of_true hr.le h.le
    · exact (eventually_lt_nhds h).mono fun _ hr => iff_of_false hr.not_ge h.not_ge
  refine (he.and (eventually_gt_nhds ht)).mono fun r hr => ?_
  rw [intervalMass_eq_sum_entries _ _ _ _ hr.2.le, intervalMass_eq_sum_entries _ _ _ _ ht.le]
  exact sum_congr (filter_congr hr.1) fun _ _ => rfl

include hm hx in
private theorem hasDerivAt_level (θ : ℝ) (u : Bias) {t : ℝ} (ht : 0 < t)
    (hn : ∀ y ∈ s, entryTime x y u ≠ t) :
    HasDerivAt (fun r : ℝ => -log (intervalMass s m x u r * r ^ θ)) (-(θ / t)) t := by
  let σ := intervalMass s m x u t
  have hσ : 0 < σ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le)
  have hd := (((hasDerivAt_id' t).rpow_const (p := θ) (Or.inl ht.ne')).const_mul σ).log
    (mul_pos hσ (rpow_pos_of_pos ht θ)).ne'
  have he : σ * (1 * θ * t ^ (θ - 1)) / (σ * t ^ θ) = θ / t := by
    rw [rpow_sub_one ht.ne']
    have hp := rpow_pos_of_pos ht θ
    field_simp
  rw [he] at hd
  refine hd.neg.congr_of_eventuallyEq ?_
  refine (eventually_intervalMass_eq s m x u ht hn).mono fun r hr => ?_
  dsimp only [Pi.neg_apply]
  rw [hr]

include hm hx hθ in
/-- Removing the finitely many entry times, the decrease of the level
variable yields a subintegral of the whole kernel (the appendix). -/
theorem integral_kernel_level_le (T : WithTop ℝ) (u : Bias) (hi : Integrable k)
    (hp : ∀ v, 0 ≤ k v) :
    let f := fun t : ℝ => (θ / t) * k (-log (intervalMass s m x u t * t ^ θ))
    IntegrableOn f (lengthRange T) ∧ (∫ t in lengthRange T, f t) ≤ ∫ v, k v := by
  intro f
  let R := s.image (fun y => entryTime x y u)
  let S := lengthRange T \ (R : Set ℝ)
  let U (t : ℝ) := -log (intervalMass s m x u t * t ^ θ)
  have hs : MeasurableSet S := (measurableSet_lengthRange T).diff R.finite_toSet.measurableSet
  have hae : lengthRange T =ᵐ[volume] S := by
    have h : ∀ᵐ t : ℝ, t ∉ R := by
      rw [ae_iff]
      simp only [not_not]
      exact R.finite_toSet.measure_zero volume
    exact h.mono fun t ht => (and_iff_left ht).symm
  have hd : ∀ t ∈ S, HasDerivWithinAt U (-(θ / t)) S t := by
    intro t ht
    exact (hasDerivAt_level hm hx θ u ht.1.1 (fun y hy he =>
      ht.2 (mem_image.mpr ⟨y, hy, he⟩))).hasDerivWithinAt
  have hanti : AntitoneOn U S := by
    intro a ha b hb hab
    have hσ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ha.1.1.le)
    exact neg_le_neg (log_le_log (mul_pos hσ (rpow_pos_of_pos ha.1.1 _))
      (mul_le_mul (monotone_intervalMass hm x u hab)
        (rpow_le_rpow ha.1.1.le hab hθ.le) (rpow_nonneg ha.1.1.le _)
        (hσ.le.trans (monotone_intervalMass hm x u hab))))
  have he := integral_image_eq_integral_deriv_smul_of_antitoneOn hs hd hanti k
  have hh := (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn hs hd hanti k).mp
    hi.integrableOn
  simp only [neg_neg, smul_eq_mul] at he hh
  rw [setIntegral_congr_set hae]
  refine ⟨?_, he.symm.le.trans (setIntegral_le_integral hi (Eventually.of_forall hp))⟩
  rw [IntegrableOn, Measure.restrict_congr_set hae]
  exact hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint measurability for a Borel kernel. -/
theorem stronglyMeasurable_interiorIntegrand_of_measurable (s : Finset ℝ)
    (m : ℝ → ℝ) (hk : Measurable k) (θ : ℝ) (Z : ℝ → E) (x : ℝ) :
    StronglyMeasurable (Function.uncurry (interiorIntegrand s m k θ Z x)) := by
  have hu : Measurable (fun p : Bias × ℝ => (p.1 : ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hσ : Measurable (fun p : Bias × ℝ => intervalMass s m x p.1 p.2) := by
    simp only [intervalMass, sum_filter]
    refine Finset.measurable_fun_sum _ fun y _ =>
      Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (measurable_const.sub (hu.mul measurable_snd)) measurable_const).inter
      (measurableSet_le measurable_const
        (measurable_const.add ((measurable_const.sub hu).mul measurable_snd)))
  have he : Function.uncurry (interiorIntegrand s m k θ Z x) =
      (fun p : Bias × ℝ => k (-log (intervalMass s m x p.1 p.2 * p.2 ^ θ)) •
        interiorIntegrand s m (fun _ => 1) θ Z x p.1 p.2) := by
    funext p
    simp only [Function.uncurry, interiorIntegrand, smul_smul, ← mul_div_assoc,
      mul_one]
  rw [he]
  exact (hk.comp (hσ.mul (measurable_snd.pow_const θ)).log.neg).stronglyMeasurable.smul
    (stronglyMeasurable_interiorIntegrand s m continuous_const θ Z x)

variable {C : ℝ}

include hm hx hθ in
private theorem interior_section_bound (T : WithTop ℝ) (u : Bias) (hk : Measurable k)
    (hi : Integrable k) (Z : ℝ → E) (hc : 0 ≤ C)
    (hC : ∀ a b : ℝ, a ≤ x → x ≤ b →
      (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * C) :
    let F := interiorIntegrand s m k θ Z x u
    IntegrableOn F (lengthRange T) ∧
      (∫ t in lengthRange T, ‖F t‖) ≤ (∫ v, ‖k v‖) * (C / θ) := by
  intro F
  have hmF : StronglyMeasurable F :=
    (stronglyMeasurable_interiorIntegrand_of_measurable s m hk θ Z x).comp_measurable
      (g := fun t : ℝ => (u, t)) (measurable_const.prodMk measurable_id)
  obtain ⟨hg, hbound⟩ := integral_kernel_level_le hm hx hθ T u hi.norm (fun _ => norm_nonneg _)
  let g (t : ℝ) := θ / t * ‖k (-log (intervalMass s m x u t * t ^ θ))‖
  have hl : ∀ᵐ t ∂volume.restrict (lengthRange T), ‖F t‖ ≤ g t * (C / θ) := by
    refine (ae_restrict_mem (measurableSet_lengthRange T)).mono fun t ht => ?_
    have ht' : 0 < t := ht.1
    have hσ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht'.le)
    have hc' := hC _ _ (sub_le_self x (mul_nonneg (bias_pos u).le ht'.le))
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (bias_lt_one u).le) ht'.le))
    have hsum : ‖∑ y ∈ s with x - (u : ℝ) * t ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t,
        m y • Z y‖ ≤ intervalMass s m x u t * C := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun y hy => ?_).trans hc')
      rw [norm_smul, Real.norm_of_nonneg (hm y (mem_filter.mp hy).1).le]
    dsimp only [F, interiorIntegrand, g]
    rw [norm_smul, norm_div, Real.norm_of_nonneg (mul_pos hσ ht').le]
    refine (mul_le_mul_of_nonneg_left hsum
      (div_nonneg (norm_nonneg _) (mul_pos hσ ht').le)).trans_eq ?_
    field_simp
  have hiF : IntegrableOn F (lengthRange T) :=
    (Integrable.mul_const hg (C / θ)).mono' hmF.aestronglyMeasurable hl
  refine ⟨hiF, (integral_mono_ae (Integrable.norm hiF) (Integrable.mul_const hg _) hl).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hbound (div_nonneg hc hθ.le)

include hm hx hθ in
/-- The noncompact case needed for the envelope and its difference with
the original density. -/
theorem integrable_interiorIntegrand_of_integrable [CompleteSpace E] (T : WithTop ℝ)
    (hk : Measurable k) (hi : Integrable k) (Z : ℝ → E) :
    Integrable (Function.uncurry (interiorIntegrand s m k θ Z x))
      (biasMeasure.prod (volume.restrict (lengthRange T))) ∧
      ∀ u, IntegrableOn (interiorIntegrand s m k θ Z x u) (lengthRange T) := by
  obtain ⟨z, _, hz⟩ := s.exists_max_image (fun y => ‖Z y‖) ⟨x, hx⟩
  have hC : ∀ a b : ℝ, a ≤ x → x ≤ b →
      (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * ‖Z z‖ := by
    intro a b _ _
    rw [sum_mul]
    exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
      (hz y (mem_filter.mp hy).1) (hm y (mem_filter.mp hy).1).le
  have h (u : Bias) := interior_section_bound hm hx hθ T u hk hi Z (norm_nonneg _) hC
  have hF := stronglyMeasurable_interiorIntegrand_of_measurable s m hk θ Z x
  refine ⟨(integrable_prod_iff hF.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun u => (h u).1, ?_⟩, fun u => (h u).1⟩
  refine (integrable_const ((∫ v, ‖k v‖) * (‖Z z‖ / θ))).mono'
    hF.norm.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact (h u).2

include hm hx hθ in
private theorem interior_norm_le [CompleteSpace E] (T : WithTop ℝ) (hk : Measurable k)
    (hi : Integrable k) (Z : ℝ → E) (hc : 0 ≤ C)
    (hC : ∀ a b : ℝ, a ≤ x → x ≤ b →
      (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * C) :
    ‖interiorAverage s m k θ T Z x‖ ≤ (∫ v, ‖k v‖) * C := by
  let F := interiorIntegrand s m k θ Z x
  have hu : Integrable (fun u => ∫ t in lengthRange T, F u t) biasMeasure :=
    (integrable_interiorIntegrand_of_integrable hm hx hθ T hk hi Z).1.integral_prod_left
  have h : ‖∫ u, ∫ t in lengthRange T, F u t ∂volume ∂biasMeasure‖ ≤
      (∫ v, ‖k v‖) * (C / θ) := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono hu.norm (integrable_const _) fun u =>
        (norm_integral_le_integral_norm _).trans
          (interior_section_bound hm hx hθ T u hk hi Z hc hC).2).trans_eq ?_)
    rw [integral_const, probReal_univ, one_smul]
  rw [interiorAverage, norm_smul, Real.norm_of_nonneg hθ.le]
  refine (mul_le_mul_of_nonneg_left h hθ.le).trans_eq ?_
  field_simp

include hm hθ in
/-- Uniform bound for every Borel `L¹` kernel, including signed kernels. -/
theorem sum_sq_interiorAverage_le_of_integrable [CompleteSpace E] (T : WithTop ℝ)
    (hk : Measurable k) (hi : Integrable k) (Z : ℝ → E) :
    (∑ x ∈ s, m x * ‖interiorAverage s m k θ T Z x‖ ^ 2) ≤
      16 * (∫ v, ‖k v‖) ^ 2 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2 := by
  let D := ∫ v, ‖k v‖
  have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  let f (y : ℝ) := D * ‖Z y‖
  suffices (∑ x ∈ s, m x * ‖interiorAverage s m k θ T Z x‖ ^ 2) ≤
      16 * ∑ x ∈ s, m x * f x ^ 2 by
    refine this.trans_eq ?_
    rw [mul_assoc, mul_sum (a := (∫ v, ‖k v‖) ^ 2)]
    refine congrArg (16 * ·) (sum_congr rfl fun y _ => ?_)
    dsimp only [f, D]
    ring
  refine sum_sq_le_of_interval_means hm f _ (fun y _ => mul_nonneg hD (norm_nonneg _))
    (fun _ _ => norm_nonneg _) ?_
  intro x hx v hv hv'
  by_contra hn
  rcases hD.eq_or_lt with he | hp
  · obtain ⟨z, _, hz⟩ := s.exists_max_image (fun y => ‖Z y‖) ⟨x, hx⟩
    have hc : ∀ a b : ℝ, a ≤ x → x ≤ b →
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
          (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * ‖Z z‖ := by
      intro a b _ _
      rw [sum_mul]
      exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
        (hz y (mem_filter.mp hy).1) (hm y (mem_filter.mp hy).1).le
    have h := interior_norm_le hm hx hθ T hk hi Z (norm_nonneg _) hc
    change _ ≤ D * _ at h
    rw [← he, zero_mul] at h
    exact (hv.trans hv').not_ge h
  · have hc : ∀ a b : ℝ, a ≤ x → x ≤ b →
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
          (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * (v / D) := by
      intro a b ha hb
      rw [← mul_div_assoc, le_div_iff₀ hp, sum_mul]
      refine le_trans (sum_le_sum fun y _ => ?_) (le_of_not_gt fun h => hn ⟨a, b, ha, hb, h⟩)
      change m y * ‖Z y‖ * D ≤ m y * (D * ‖Z y‖)
      exact le_of_eq (by ring)
    exact hv'.not_ge ((interior_norm_le hm hx hθ T hk hi Z (div_pos hv hp).le hc).trans_eq
      (mul_div_cancel₀ _ hp.ne'))

include hm hx hθ in
theorem interiorAverage_sub_kernel [CompleteSpace E] {l : ℝ → ℝ} (T : WithTop ℝ)
    (hk : Measurable k) (hi : Integrable k) (hl : Measurable l) (hj : Integrable l)
    (Z : ℝ → E) :
    interiorAverage s m (k - l) θ T Z x =
      interiorAverage s m k θ T Z x - interiorAverage s m l θ T Z x := by
  have hf := integrable_interiorIntegrand_of_integrable hm hx hθ T hk hi Z
  have hg := integrable_interiorIntegrand_of_integrable hm hx hθ T hl hj Z
  have hfi : Integrable (fun u => ∫ t in lengthRange T,
      interiorIntegrand s m k θ Z x u t) biasMeasure := hf.1.integral_prod_left
  have hgi : Integrable (fun u => ∫ t in lengthRange T,
      interiorIntegrand s m l θ Z x u t) biasMeasure := hg.1.integral_prod_left
  suffices (∫ u, ∫ t in lengthRange T,
      interiorIntegrand s m (k - l) θ Z x u t ∂volume ∂biasMeasure) =
      (∫ u, ∫ t in lengthRange T, interiorIntegrand s m k θ Z x u t ∂volume ∂biasMeasure) -
      (∫ u, ∫ t in lengthRange T, interiorIntegrand s m l θ Z x u t ∂volume ∂biasMeasure) by
    exact (congrArg (θ • ·) this).trans (smul_sub _ _ _)
  rw [← integral_sub hfi hgi]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_sub (hf.2 u) (hg.2 u)]
  simp only [interiorIntegrand, Pi.sub_apply, sub_div, sub_smul]

include hm hθ in
/-- The kernel perturbation estimate from the appendix. The operator norm
of the difference is at most four times the kernel `L¹` distance. -/
theorem sum_sq_sub_interiorAverage_le [CompleteSpace E] {l : ℝ → ℝ} (T : WithTop ℝ)
    (hk : Measurable k) (hi : Integrable k) (hl : Measurable l) (hj : Integrable l)
    (Z : ℝ → E) :
    (∑ x ∈ s, m x * ‖interiorAverage s m k θ T Z x - interiorAverage s m l θ T Z x‖ ^ 2) ≤
      16 * (∫ v, ‖k v - l v‖) ^ 2 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) (sum_sq_interiorAverage_le_of_integrable hm hθ T
    (hk.sub hl) (hi.sub hj) Z)
  refine sum_congr rfl fun x hx => ?_
  rw [interiorAverage_sub_kernel hm hx hθ T hk hi hl hj Z]

/-! ## The envelope error -/

theorem measurable_kernelEnvelope (hp : ∀ v, 0 ≤ k v) (hb : BddAbove (Set.range k)) :
    Measurable (kernelEnvelope k) := by
  have he : kernelEnvelope k = fun v => (exp v * kernelEnvelope k v) / exp v := by
    funext v
    rw [mul_div_cancel_left₀ _ (exp_pos v).ne']
  rw [he]
  exact (monotone_exp_mul_kernelEnvelope hp hb).measurable.div measurable_id.exp

private theorem exp_tail_integral (g : ℝ → ℝ) (hg : Continuous g) (hi : Integrable g) :
    let W := fun v : ℝ => ∫ t in Set.Iic v, exp (t - v) * ‖g t‖
    Integrable W ∧ (∫ v, W v) = ∫ t, ‖g t‖ := by
  intro W
  let F (p : ℝ × ℝ) := if p.1 ≤ p.2 then exp (p.1 - p.2) * ‖g p.1‖ else 0
  have hmF : Measurable F := Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    ((measurable_fst.sub measurable_snd).exp.mul (hg.measurable.comp measurable_fst).norm)
    measurable_const
  have hp (p : ℝ × ℝ) : 0 ≤ F p :=
    ite_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _)) le_rfl
  have hsec (t : ℝ) :
      Integrable (fun v => F (t, v)) ∧ (∫ v, F (t, v)) = ‖g t‖ := by
    have he : (fun v => F (t, v)) = (Set.Ici t).indicator
        (fun v => exp t * exp (-v) * ‖g t‖) := by
      funext v
      simp only [F, Set.indicator, Set.mem_Ici, sub_eq_add_neg, exp_add]
    rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_mul_const, integral_const_mul, integral_exp_neg_Ioi, ← exp_add, add_neg_cancel,
      exp_zero, one_mul]
    refine ⟨?_, rfl⟩
    rw [integrable_indicator_iff measurableSet_Ici,
      integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)]
    exact (Integrable.const_mul (integrableOn_exp_neg_Ioi t) _).mul_const _
  have hF : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hmF.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun t => (hsec t).1, ?_⟩
    refine hi.norm.congr <| Eventually.of_forall fun t => ?_
    simp only [Real.norm_of_nonneg (hp _), (hsec t).2]
  have hw : W = fun v => ∫ t, F (t, v) := by
    ext v
    rw [show (fun t => F (t, v)) = (Set.Iic v).indicator
      (fun t => exp (t - v) * ‖g t‖) from by
        ext t; simp only [F, Set.indicator, Set.mem_Iic], integral_indicator measurableSet_Iic]
  rw [hw, ← integral_prod_symm _ hF, integral_prod _ hF]
  exact ⟨hF.integral_prod_right, integral_congr_ae (Eventually.of_forall fun t => (hsec t).2)⟩

/-- The pointwise convolution estimate in the appendix. -/
theorem kernelEnvelope_sub_le (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    (hp : ∀ v, 0 ≤ k v) (v : ℝ) :
    kernelEnvelope k v - k v ≤ ∫ t in Set.Iic v, exp (t - v) * ‖deriv k t‖ := by
  let F (t : ℝ) := exp (t - v) * k t
  let D (t : ℝ) := exp (t - v) * k t + exp (t - v) * deriv k t
  let G (t : ℝ) := exp (t - v) * ‖deriv k t‖
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have h := (((hasDerivAt_id' t).sub_const v).exp).mul
      ((hk.differentiable one_ne_zero) t).hasDerivAt
    rw [mul_one] at h
    exact h
  have hE : Continuous (fun t => exp (t - v)) := (continuous_id'.sub continuous_const).rexp
  have hD : Continuous D := (hE.mul hk.continuous).add (hE.mul (hk.continuous_deriv le_rfl))
  have hi : Integrable G :=
    (hE.mul (hk.continuous_deriv le_rfl).norm).integrable_of_hasCompactSupport
    hc.deriv.norm.mul_left
  rw [sub_le_iff_le_add, kernelEnvelope]
  refine csSup_le ⟨_, v, le_rfl, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := v)
    (fun t _ => hd t) (hD.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ha, show F v = k v by
    simp only [F, sub_self, exp_zero, one_mul]] at he
  have lower : (∫ t in Set.Ioc a v, -G t) ≤ ∫ t in Set.Ioc a v, D t := by
    have hI : IntegrableOn D (Set.Ioc a v) :=
      hD.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine integral_mono (Integrable.neg hi.restrict) hI fun t => ?_
    change -(exp (t - v) * ‖deriv k t‖) ≤ exp (t - v) * k t + exp (t - v) * deriv k t
    rw [← mul_neg, ← mul_add, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((neg_abs_le _).trans (le_add_of_nonneg_left (hp _)))
      (exp_pos _).le
  have htop : (∫ t in Set.Ioc a v, G t) ≤ ∫ t in Set.Iic v, G t :=
    integral_mono_measure (Measure.restrict_mono Set.Ioc_subset_Iic_self le_rfl)
      (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _)) hi.restrict
  rw [integral_neg, he] at lower
  change F a ≤ (∫ t in Set.Iic v, G t) + k v
  linarith only [lower, htop]

theorem kernel_bddAbove (hk : Continuous k) (hc : HasCompactSupport k) :
    BddAbove (Set.range k) := by
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hk
  refine ⟨K, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hK x))

/-- The noncompact envelope is integrable. Its excess in `L¹` is bounded
by the integral of the absolute derivative of the original density. -/
theorem integrable_kernelEnvelope_and_error (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    (hp : ∀ v, 0 ≤ k v) :
    Integrable (kernelEnvelope k) ∧
      (∫ v, ‖kernelEnvelope k v - k v‖) ≤ ∫ v, ‖deriv k v‖ := by
  obtain ⟨hi, he⟩ := exp_tail_integral (deriv k) (hk.continuous_deriv le_rfl)
    ((hk.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv)
  have hb := kernel_bddAbove hk.continuous hc
  have hle (v : ℝ) : ‖kernelEnvelope k v - k v‖ ≤
      ∫ t in Set.Iic v, exp (t - v) * ‖deriv k t‖ := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (le_kernelEnvelope hp hb v))]
    exact kernelEnvelope_sub_le hk hc hp v
  have hd : Integrable (fun v => kernelEnvelope k v - k v) :=
    hi.mono' ((measurable_kernelEnvelope hp hb).sub hk.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall hle)
  refine ⟨?_, (integral_mono hd.norm hi hle).trans_eq he⟩
  exact (hd.add (hk.continuous.integrable_of_hasCompactSupport hc)).congr
    (Eventually.of_forall fun _ => sub_add_cancel _ _)

include hm hθ in
theorem sum_sq_envelope_error_le [CompleteSpace E] (T : WithTop ℝ)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) (hp : ∀ v, 0 ≤ k v)
    (Z : ℝ → E) :
    (∑ x ∈ s, m x * ‖interiorAverage s m (kernelEnvelope k) θ T Z x -
      interiorAverage s m k θ T Z x‖ ^ 2) ≤
      16 * (∫ v, ‖deriv k v‖) ^ 2 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2 := by
  obtain ⟨hi, he⟩ := integrable_kernelEnvelope_and_error hk hc hp
  refine (sum_sq_sub_interiorAverage_le hm hθ T
    (measurable_kernelEnvelope hp (kernel_bddAbove hk.continuous hc)) hi
    hk.continuous.measurable (hk.continuous.integrable_of_hasCompactSupport hc) Z).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _)) he 2)
      (by norm_num)) (sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _))

end RemovableSingularityLean.OrderedLine
