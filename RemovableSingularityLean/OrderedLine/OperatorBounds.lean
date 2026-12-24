/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.Crossing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector-valued averages on the finite ordered line

Appendix. The proof of the maximal estimate
works directly on the ordered atoms. A minimal cover by intervals has
multiplicity at most two, regardless of the individual masses.
-/

public section

open Finset MeasureTheory Real
open scoped InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ L J C : ℝ} {T : WithTop ℝ}

private theorem integrable_sections {F : Type*} [NormedAddCommGroup F] {f : Bias → ℝ → F}
    {S : Set ℝ} (hS : MeasurableSet S) (hf : StronglyMeasurable (Function.uncurry f))
    {g : ℝ → ℝ} (hg : IntegrableOn g S) (h : ∀ u, ∀ t ∈ S, ‖f u t‖ ≤ g t) :
    Integrable (Function.uncurry f) (biasMeasure.prod (volume.restrict S)) ∧
      ∀ u, IntegrableOn (f u) S := by
  constructor
  · have hm : ∀ᵐ p ∂biasMeasure.prod (volume.restrict S), p.2 ∈ S :=
      (measurePreserving_snd (μ := biasMeasure) (ν := volume.restrict S)).quasiMeasurePreserving.ae
        (ae_restrict_mem hS)
    exact (Integrable.comp_snd hg biasMeasure).mono' hf.aestronglyMeasurable
      (hm.mono fun p hp => h _ _ hp)
  · intro u
    have hu : StronglyMeasurable (f u) :=
      hf.comp_measurable (g := fun q : ℝ => (u, q)) (measurable_const.prodMk measurable_id)
    exact Integrable.mono' hg hu.aestronglyMeasurable
      ((ae_restrict_mem hS).mono fun t ht => h u t ht)

/-- The integrand of `interiorAverage` before multiplication by `θ`. -/
@[expose] noncomputable def interiorIntegrand (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (Z : ℝ → E) (x : ℝ) (u : Bias) (t : ℝ) : E :=
  (k (-log (intervalMass s m x u t * t ^ θ)) / (intervalMass s m x u t * t)) •
    (∑ y ∈ s with x - (u : ℝ) * t ≤ y ∧ y ≤ x + (1 - (u : ℝ)) * t, m y • Z y)

theorem stronglyMeasurable_interiorIntegrand (s : Finset ℝ) (m : ℝ → ℝ) (hk : Continuous k)
    (θ : ℝ) (Z : ℝ → E) (x : ℝ) :
    StronglyMeasurable (Function.uncurry (interiorIntegrand s m k θ Z x)) := by
  have hu : Measurable (fun p : Bias × ℝ => (p.1 : ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hI (y : ℝ) : MeasurableSet {p : Bias × ℝ |
      x - (p.1 : ℝ) * p.2 ≤ y ∧ y ≤ x + (1 - (p.1 : ℝ)) * p.2} :=
    (measurableSet_le (measurable_const.sub (hu.mul measurable_snd)) measurable_const).inter
      (measurableSet_le measurable_const
        (measurable_const.add ((measurable_const.sub hu).mul measurable_snd)))
  have hσ : Measurable (fun p : Bias × ℝ => intervalMass s m x p.1 p.2) := by
    simp only [intervalMass, sum_filter]
    exact Finset.measurable_fun_sum _ fun y _ =>
      Measurable.ite (hI y) measurable_const measurable_const
  have hZ : StronglyMeasurable (fun p : Bias × ℝ =>
      ∑ y ∈ s with x - (p.1 : ℝ) * p.2 ≤ y ∧ y ≤ x + (1 - (p.1 : ℝ)) * p.2, m y • Z y) := by
    simp only [sum_filter]
    exact Finset.stronglyMeasurable_fun_sum _ fun y _ =>
      StronglyMeasurable.ite (hI y) stronglyMeasurable_const stronglyMeasurable_const
  exact ((hk.measurable.comp (hσ.mul (measurable_snd.pow_const θ)).log.neg).div
    (hσ.mul measurable_snd)).stronglyMeasurable.smul hZ

variable (hm : ∀ y ∈ s, 0 < m y) (hx : x ∈ s)

include hm in
private theorem norm_vector_mass_le {r : Finset ℝ} (hr : r ⊆ s) (Z : ℝ → E) :
    ‖∑ y ∈ r, m y • Z y‖ ≤ ∑ y ∈ r, m y * ‖Z y‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hm y (hr hy)).le]

include hm hx in
private theorem norm_interiorIntegrand_le (Z : ℝ → E)
    (hC : ∀ a b : ℝ, a ≤ x → x ≤ b →
      (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * C)
    (k : ℝ → ℝ) (θ : ℝ) (u : Bias) {t : ℝ} (ht : 0 < t) :
    ‖interiorIntegrand s m k θ Z x u t‖ ≤
      ‖k (-log (intervalMass s m x u t * t ^ θ))‖ / t * C := by
  have hσ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le)
  have hc := hC _ _ (sub_le_self x (mul_nonneg (bias_pos u).le ht.le))
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (bias_lt_one u).le) ht.le))
  rw [interiorIntegrand, norm_smul, norm_div, Real.norm_of_nonneg (mul_pos hσ ht).le]
  refine (mul_le_mul_of_nonneg_left
    ((norm_vector_mass_le hm (filter_subset _ _) Z).trans hc)
    (div_nonneg (norm_nonneg _) (mul_pos hσ ht).le)).trans_eq ?_
  change _ / (intervalMass s m x u t * t) * (intervalMass s m x u t * C) = _
  field_simp

include hm hx in
private theorem interior_majorant (hθ : 0 < θ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ u : Bias, ∀ t : ℝ, 0 < t →
      ‖k (-log (intervalMass s m x u t * t ^ θ))‖ / t ≤ g t := by
  let M := ∑ y ∈ s, m y
  have hM : 0 < M := (hm x hx).trans_le (single_le_sum (fun y hy => (hm y hy).le) hx)
  let a := (exp (-(L + J)) / M) ^ θ⁻¹
  let b := (exp (-(L - J)) / m x) ^ θ⁻¹
  have ha : 0 < a := rpow_pos_of_pos (div_pos (exp_pos _) hM) _
  obtain ⟨K, hK⟩ :=
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).exists_bound_of_continuous hk
  refine ⟨(Set.Icc a b).indicator (fun _ => K / a),
    IntegrableOn.integrable_indicator (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      measurableSet_Icc,
    fun u t ht => ?_⟩
  have hσ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le)
  have hp := mul_pos hσ (rpow_pos_of_pos ht θ)
  by_cases h : k (-log (intervalMass s m x u t * t ^ θ)) = 0
  · rw [h, norm_zero, zero_div]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg ((norm_nonneg _).trans (hK 0)) ha.le) _
  have hat : a ≤ t := by
    dsimp only [a]
    rw [rpow_inv_le_iff_of_pos (div_pos (exp_pos _) hM).le ht.le hθ,
      div_le_iff₀' hM]
    exact ((le_log_iff_exp_le hp).mp (neg_le.mp (hs h).2)).trans
      (mul_le_mul_of_nonneg_right (intervalMass_le_total hm _ _ _) (rpow_nonneg ht.le _))
  have htb : t ≤ b := by
    dsimp only [b]
    rw [le_rpow_inv_iff_of_pos ht.le (div_pos (exp_pos _) (hm x hx)).le hθ,
      le_div_iff₀' (hm x hx)]
    exact (mul_le_mul_of_nonneg_right (mass_le_intervalMass hm hx u ht.le)
      (rpow_nonneg ht.le _)).trans ((log_le_iff_le_exp hp).mp (le_neg.mp (hs h).1))
  rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hat, htb⟩)]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) ha hat).trans
    (div_le_div_of_nonneg_right (hK _) ha.le)

include hm hx in
/-- Joint integrability and integrability of each section for every field
on the finite support, including when `T = ⊤`. -/
theorem integrable_interiorIntegrand [CompleteSpace E] (hθ : 0 < θ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (Z : ℝ → E) (T : WithTop ℝ) :
    Integrable (Function.uncurry (interiorIntegrand s m k θ Z x))
      (biasMeasure.prod (volume.restrict (lengthRange T))) ∧
      ∀ u, IntegrableOn (interiorIntegrand s m k θ Z x u) (lengthRange T) := by
  obtain ⟨g, hi, hg⟩ := interior_majorant hm hx hθ hk hs
  obtain ⟨z, _, hz⟩ := s.exists_max_image (fun y => ‖Z y‖) ⟨x, hx⟩
  have hc : ∀ a b : ℝ, a ≤ x → x ≤ b →
      (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * ‖Z z‖ := by
    intro a b _ _
    rw [sum_mul]
    exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
      (hz y (mem_filter.mp hy).1) (hm y (mem_filter.mp hy).1).le
  refine integrable_sections (measurableSet_lengthRange T)
    (stronglyMeasurable_interiorIntegrand s m hk θ Z x) (hi.mul_const ‖Z z‖).integrableOn
    fun u t ht => ?_
  exact (norm_interiorIntegrand_le hm hx Z hc k θ u ht.1).trans
    (mul_le_mul_of_nonneg_right (hg u t ht.1) (norm_nonneg _))

include hm hx in
private theorem interiorIntegrand_one (k : ℝ → ℝ) (θ : ℝ) (u : Bias)
    {t : ℝ} (ht : 0 < t) :
    interiorIntegrand s m k θ (fun _ => (1 : ℝ)) x u t =
      k (-log (intervalMass s m x u t * t ^ θ)) / t := by
  have hσ := (hm x hx).trans_le (mass_le_intervalMass hm hx u ht.le)
  simp only [interiorIntegrand, smul_eq_mul, mul_one]
  change _ / (intervalMass s m x u t * t) * intervalMass s m x u t = _
  field_simp

include hm hx in
/-- Pointwise maximal domination. Any common bound on the weighted means
over the intervals containing `x` controls the interior average at `x`. -/
theorem norm_interiorAverage_le_mean_bound [CompleteSpace E] (hθ : 0 < θ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (Z : ℝ → E) (T : WithTop ℝ)
    (hC : ∀ a b : ℝ, a ≤ x → x ≤ b →
      (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * C) :
    ‖interiorAverage s m k θ T Z x‖ ≤ interiorAverage s m k θ T (fun _ => (1 : ℝ)) x * C := by
  let f := interiorIntegrand s m k θ Z x
  let g := interiorIntegrand s m k θ (fun _ => (1 : ℝ)) x
  have hi := integrable_interiorIntegrand hm hx hθ hk hs (fun _ => (1 : ℝ)) T
  have hiZ := integrable_interiorIntegrand hm hx hθ hk hs Z T
  have hf : Integrable (fun u => ∫ t in lengthRange T, f u t) biasMeasure :=
    hiZ.1.integral_prod_left
  have hu : Integrable (fun u => ∫ t in lengthRange T, g u t) biasMeasure :=
    hi.1.integral_prod_left
  change ‖θ • ∫ u, ∫ t in lengthRange T, f u t ∂volume ∂biasMeasure‖ ≤
    (θ * ∫ u, ∫ t in lengthRange T, g u t ∂volume ∂biasMeasure) * C
  rw [norm_smul, Real.norm_of_nonneg hθ.le, mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae hf.norm (hu.mul_const C)
      (Filter.Eventually.of_forall fun u => ?_))) hθ.le
  dsimp only
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (Integrable.norm (hiZ.2 u)) (Integrable.mul_const (hi.2 u) C)
    ((ae_restrict_mem (measurableSet_lengthRange T)).mono fun t ht => ?_))
  dsimp only [f, g]
  rw [interiorIntegrand_one hm hx k θ u ht.1,
    ← Real.norm_of_nonneg (hp (-log (intervalMass s m x u t * t ^ θ)))]
  exact norm_interiorIntegrand_le hm hx Z hC k θ u ht.1

include hm hx in
theorem edgeMass_nonneg (hp : ∀ v, 0 ≤ k v) (θ : ℝ) (T : WithTop ℝ) :
    0 ≤ edgeMass s m k θ T x := by
  refine integral_nonneg fun u => sum_nonneg fun y hy =>
    setIntegral_nonneg measurableSet_Ioc fun q hq => ?_
  exact div_nonneg (hp _) (entryMass_pos hm hx (mem_filter.mp hy).2.1 u hq.1.le).le

include hm hx in
theorem interiorAverage_one_le_one (hθ : 0 < θ) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (hone : ∫ v, k v = 1) :
    interiorAverage s m k θ T (fun _ => (1 : ℝ)) x ≤ 1 :=
  (le_add_of_nonneg_right (edgeMass_nonneg hm hx hp θ T)).trans
    (interiorAverage_one_add_edgeMass_le_one hm hx hθ hT hk hs hp hone)

/-! ## The maximal inequality on an ordered finite support -/

/-- In a minimal subcover only the furthest left and furthest right
intervals at a point can be necessary. -/
private theorem interval_subcover (r : Finset ℝ) (a b : ℝ → ℝ)
    (h : ∀ i ∈ r, a i ≤ i ∧ i ≤ b i) :
    ∃ c : Finset ℝ, c ⊆ r ∧ (∀ i ∈ r, ∃ j ∈ c, a j ≤ i ∧ i ≤ b j) ∧
      ∀ y, (c.filter fun j => a j ≤ y ∧ y ≤ b j).card ≤ 2 := by
  classical
  let covers (c : Finset ℝ) := ∀ i ∈ r, ∃ j ∈ c, a j ≤ i ∧ i ≤ b j
  let family := r.powerset.filter covers
  have hr : r ∈ family :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun i hi => ⟨i, hi, h i hi⟩⟩
  obtain ⟨c, hc, hmin⟩ := family.exists_min_image Finset.card ⟨r, hr⟩
  obtain ⟨hc', hcov⟩ := mem_filter.mp hc
  refine ⟨c, mem_powerset.mp hc', hcov, fun y => ?_⟩
  let q := c.filter (fun j => a j ≤ y ∧ y ≤ b j)
  rcases q.eq_empty_or_nonempty with hq | hq
  · change q.card ≤ 2
    rw [hq, card_empty]
    exact Nat.zero_le _
  obtain ⟨l, hl, hleft⟩ := q.exists_min_image a hq
  obtain ⟨d, hd, hright⟩ := q.exists_max_image b hq
  refine (card_le_card (t := {l, d}) ?_).trans card_le_two
  intro i hi
  by_contra hn
  have hli : l ≠ i := fun e => hn (e ▸ mem_insert_self _ _)
  have hdi : d ≠ i := fun e => hn (e ▸ mem_insert_of_mem (mem_singleton_self _))
  apply (card_erase_lt_of_mem (mem_filter.mp hi).1).not_ge
  refine hmin (c.erase i) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hc')), ?_⟩)
  intro z hz
  obtain ⟨j, hj, hjl, hjr⟩ := hcov z hz
  by_cases he : j = i
  · subst j
    rcases le_total z y with hzy | hyz
    · exact ⟨l, mem_erase.mpr ⟨hli, (mem_filter.mp hl).1⟩, (hleft _ hi).trans hjl,
        hzy.trans (mem_filter.mp hl).2.2⟩
    · exact ⟨d, mem_erase.mpr ⟨hdi, (mem_filter.mp hd).1⟩,
        (mem_filter.mp hd).2.1.trans hyz, hjr.trans (hright _ hi)⟩
  · exact ⟨j, mem_erase.mpr ⟨he, hj⟩, hjl, hjr⟩

private theorem sum_intervals (s c : Finset ℝ) (a b f : ℝ → ℝ) :
    (∑ i ∈ c, ∑ y ∈ s with a i ≤ y ∧ y ≤ b i, f y) =
      ∑ y ∈ s, ((c.filter fun i => a i ≤ y ∧ y ≤ b i).card : ℝ) * f y := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

include hm in
private theorem interval_weak_bound {r : Finset ℝ} (hr : r ⊆ s)
    (a b g : ℝ → ℝ) (hg : ∀ y ∈ s, 0 ≤ g y)
    (h : ∀ i ∈ r, a i ≤ i ∧ i ≤ b i) {v : ℝ} (hv : 0 ≤ v)
    (hmeans : ∀ i ∈ r, (∑ y ∈ s with a i ≤ y ∧ y ≤ b i, m y) * v ≤
      ∑ y ∈ s with a i ≤ y ∧ y ≤ b i, g y) :
    (∑ i ∈ r, m i) * v ≤ 2 * ∑ y ∈ s, g y := by
  obtain ⟨c, hc, hcov, hn⟩ := interval_subcover r a b h
  have hl : ∑ i ∈ r, m i ≤ ∑ j ∈ c, ∑ y ∈ s with a j ≤ y ∧ y ≤ b j, m y := by
    rw [sum_intervals]
    have hm' (y : ℝ) (hy : y ∈ s) : 0 ≤
        ((c.filter fun i => a i ≤ y ∧ y ≤ b i).card : ℝ) * m y :=
      mul_nonneg (Nat.cast_nonneg _) (hm y hy).le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hr fun y hy _ => hm' y hy)
    refine sum_le_sum fun y hy => le_mul_of_one_le_left (hm y (hr hy)).le ?_
    obtain ⟨j, hj, h⟩ := hcov y hy
    exact_mod_cast (card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, h⟩⟩ :
      0 < (c.filter fun i => a i ≤ y ∧ y ≤ b i).card)
  refine (mul_le_mul_of_nonneg_right hl hv).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun i hi => hmeans i (hc hi)).trans ?_
  rw [sum_intervals, mul_sum]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (by exact_mod_cast hn y) (hg y hy)

include hm in
private theorem maximal_distribution (f h : ℝ → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x)
    (hmax : ∀ x ∈ s, ∀ v : ℝ, 0 < v → v < h x →
      ∃ a b : ℝ, a ≤ x ∧ x ≤ b ∧
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * v <
          ∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * f y)
    (v : ℝ) (hv : 0 < v) :
    (∑ x ∈ s with v < h x, m x * v) ≤
      ∑ y ∈ s with v < 2 * f y, 4 * (m y * f y) := by
  let r := s.filter (fun x => v < h x)
  have he : ∀ i ∈ r, ∃ a b : ℝ, a ≤ i ∧ i ≤ b ∧
      (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * v <
        ∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * f y :=
    fun i hi => hmax i (mem_filter.mp hi).1 v hv (mem_filter.mp hi).2
  choose! a b ha hb hmean using he
  let g (y : ℝ) := if v < 2 * f y then m y * f y else 0
  have hg (y : ℝ) (hy : y ∈ s) : 0 ≤ g y :=
    ite_nonneg (mul_nonneg (hm y hy).le (hf y hy)) le_rfl
  have htrunc (i : ℝ) (hi : i ∈ r) :
      (∑ y ∈ s with a i ≤ y ∧ y ≤ b i, m y) * (v / 2) ≤
        ∑ y ∈ s with a i ≤ y ∧ y ≤ b i, g y := by
    let q := s.filter (fun y => a i ≤ y ∧ y ≤ b i)
    have hsum : ∑ y ∈ q, m y * f y ≤
        (∑ y ∈ q, m y) * (v / 2) + ∑ y ∈ q, g y := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun y hy => ?_
      have hy' := (hm y (mem_filter.mp hy).1).le
      dsimp only [g]
      split
      · exact le_add_of_nonneg_left (mul_nonneg hy' (half_pos hv).le)
      next hn =>
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (by linarith only [hn]) hy'
    change (∑ y ∈ q, m y) * (v / 2) ≤ ∑ y ∈ q, g y
    have hh : (∑ y ∈ q, m y) * v < ∑ y ∈ q, m y * f y := hmean i hi
    linarith only [hsum, hh]
  have hw := interval_weak_bound hm (filter_subset _ s) a b g hg
    (fun i hi => ⟨ha i hi, hb i hi⟩) (half_pos hv).le htrunc
  have he' : (∑ y ∈ s, g y) = ∑ y ∈ s with v < 2 * f y, m y * f y := by rw [sum_filter]
  rw [he'] at hw
  rw [← sum_mul, ← mul_sum]
  linarith only [hw]

include hm in
/-- Integrating the truncated distributional bound gives a universal
squared-norm constant, independent of the spacing and the masses. -/
theorem sum_sq_le_of_interval_means (f h : ℝ → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x)
    (hh : ∀ x ∈ s, 0 ≤ h x)
    (hmax : ∀ x ∈ s, ∀ v : ℝ, 0 < v → v < h x →
      ∃ a b : ℝ, a ≤ x ∧ x ≤ b ∧
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * v <
          ∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * f y) :
    (∑ x ∈ s, m x * h x ^ 2) ≤ 16 * ∑ x ∈ s, m x * f x ^ 2 := by
  let F (x : ℝ) := (Set.Ioo 0 (h x)).indicator (fun v => m x * v)
  let G (x : ℝ) := (Set.Ioo 0 (2 * f x)).indicator (fun _ => 4 * (m x * f x))
  have hiF (x : ℝ) (_ : x ∈ s) : Integrable (F x) :=
    (((continuous_const.mul continuous_id').continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hiG (x : ℝ) (_ : x ∈ s) : Integrable (G x) :=
    ((integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set
      Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hle (v : ℝ) : ∑ x ∈ s, F x v ≤ ∑ x ∈ s, G x v := by
    by_cases hv : 0 < v
    · simpa only [F, G, Set.indicator, Set.mem_Ioo, hv, true_and, sum_filter] using
        maximal_distribution hm f h hf hmax v hv
    · simp only [F, G, Set.indicator, Set.mem_Ioo, hv, false_and, ite_false, sum_const_zero,
        le_refl]
  have hI := integral_mono (integrable_finsetSum s hiF) (integrable_finsetSum s hiG) hle
  rw [integral_finsetSum s hiF, integral_finsetSum s hiG] at hI
  have hF : (∑ x ∈ s, ∫ v, F x v) = (∑ x ∈ s, m x * h x ^ 2) / 2 := by
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hh x hx), intervalIntegral.integral_const_mul,
      integral_id]
    ring
  have hG : (∑ x ∈ s, ∫ v, G x v) = 8 * ∑ x ∈ s, m x * f x ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    dsimp only [G]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (mul_nonneg zero_le_two (hf x hx)),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hF, hG] at hI
  linarith only [hI]

include hm in
/-- The unweighted bound for `H` in the appendix. In squared norms the
constant is 16. The same proof works for every finite or infinite cutoff. -/
theorem sum_sq_interiorAverage_le [CompleteSpace E] (hθ : 0 < θ) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (hone : ∫ v, k v = 1) (Z : ℝ → E) :
    (∑ x ∈ s, m x * ‖interiorAverage s m k θ T Z x‖ ^ 2) ≤
      16 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2 := by
  refine sum_sq_le_of_interval_means hm _ _ (fun x _ => norm_nonneg _)
    (fun x _ => norm_nonneg _) ?_
  intro x hx v hv h
  by_contra hn
  have hc : ∀ a b : ℝ, a ≤ x → x ≤ b →
      (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y * ‖Z y‖) ≤
        (∑ y ∈ s with a ≤ y ∧ y ≤ b, m y) * v :=
    fun a b ha hb => le_of_not_gt fun h' => hn ⟨a, b, ha, hb, h'⟩
  exact h.not_ge ((norm_interiorAverage_le_mean_bound hm hx hθ hk hs hp Z T hc).trans
    (mul_le_of_le_one_left hv.le (interiorAverage_one_le_one hm hx hθ hT hk hs hp hone)))

/-! ## The entry integrals -/

/-- The summand density defining `B_Y` in the appendix. -/
@[expose] noncomputable def edgeIntegrand (s : Finset ℝ) (m k : ℝ → ℝ)
    (θ : ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (x y : ℝ) (u : Bias) (q : ℝ) : ℝ :=
  entryDensity s m k θ x y u q * ⟪Y u x y, Z y - entryMean s m Z x y u q⟫_ℝ

theorem measurable_entryTime (x y : ℝ) : Measurable (entryTime x y) := by
  change Measurable (fun u => entryTime x y u)
  by_cases h : x < y
  · simp only [entryTime, ite_eq_left h]
    exact measurable_const.div (measurable_const.sub measurable_subtype_coe)
  · simp only [entryTime, ite_eq_right h]
    exact measurable_const.div measurable_subtype_coe

private theorem measurable_entryMass (s : Finset ℝ) (m : ℝ → ℝ) (x y : ℝ) :
    Measurable (Function.uncurry (entryMass s m x y)) := by
  change Measurable (fun p : Bias × ℝ => entryMass s m x y p.1 p.2)
  simp only [entryMass, preceding, sum_filter]
  refine Measurable.add (Finset.measurable_fun_sum _ fun z _ => ?_) measurable_snd
  exact Measurable.ite (measurableSet_lt ((measurable_entryTime x z).comp measurable_fst)
    ((measurable_entryTime x y).comp measurable_fst)) measurable_const measurable_const

theorem measurable_entryDensity (s : Finset ℝ) (m : ℝ → ℝ) (hk : Continuous k)
    (θ x y : ℝ) : Measurable (Function.uncurry (entryDensity s m k θ x y)) := by
  have hσ := measurable_entryMass s m x y
  have ht : Measurable (fun p : Bias × ℝ => entryTime x y p.1 ^ θ) :=
    ((measurable_entryTime x y).comp measurable_fst).pow_const θ
  exact (hk.measurable.comp (hσ.mul ht).log.neg).div hσ

theorem stronglyMeasurable_entryMean (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) (x y : ℝ) :
    StronglyMeasurable (Function.uncurry (entryMean s m Z x y)) := by
  have hz : StronglyMeasurable (fun p : Bias × ℝ =>
      ∑ z ∈ preceding s x y p.1, m z • Z z) := by
    simp only [preceding, sum_filter]
    refine Finset.stronglyMeasurable_fun_sum _ fun z _ => ?_
    exact StronglyMeasurable.ite (measurableSet_lt
      ((measurable_entryTime x z).comp measurable_fst)
      ((measurable_entryTime x y).comp measurable_fst)) stronglyMeasurable_const
        stronglyMeasurable_const
  exact (measurable_entryMass s m x y).inv.stronglyMeasurable.smul
    (hz.add (measurable_snd.stronglyMeasurable.smul stronglyMeasurable_const))

variable {Y : Bias → ℝ → ℝ → E}

theorem stronglyMeasurable_edgeIntegrand (s : Finset ℝ) (m : ℝ → ℝ) (hk : Continuous k)
    (θ : ℝ) (Z : ℝ → E) (hY : StronglyMeasurable (fun u => Y u x y)) :
    StronglyMeasurable (Function.uncurry (edgeIntegrand s m k θ Y Z x y)) :=
  (measurable_entryDensity s m hk θ x y).stronglyMeasurable.mul
    ((hY.comp_measurable measurable_fst).inner
      (stronglyMeasurable_const.sub (stronglyMeasurable_entryMean s m Z x y)))

include hm hx in
theorem norm_entryMean_le {Z : ℝ → E} (hZ : ∀ z ∈ s, ‖Z z‖ ≤ C)
    (hy : y ∈ s) (hne : y ≠ x) (u : Bias) {q : ℝ} (hq : 0 ≤ q) :
    ‖entryMean s m Z x y u q‖ ≤ C := by
  have hσ := entryMass_pos hm hx hne u hq
  have hsub : preceding s x y u ⊆ s := filter_subset _ _
  rw [entryMean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), inv_mul_le_iff₀ hσ]
  refine (norm_add_le _ _).trans ?_
  rw [entryMass, add_mul, sum_mul, norm_smul, Real.norm_of_nonneg hq]
  refine add_le_add ((norm_vector_mass_le hm hsub Z).trans ?_)
    (mul_le_mul_of_nonneg_left (hZ y hy) hq)
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hZ z (hsub hz)) (hm z (hsub hz)).le

include hm hx in
private theorem norm_edgeIntegrand_le (θ : ℝ) (hp : ∀ v, 0 ≤ k v)
    {Z : ℝ → E} (hZ : ∀ z ∈ s, ‖Z z‖ ≤ C) (hy : y ∈ s) (hne : y ≠ x) (u : Bias)
    (hY : ‖Y u x y‖ ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    ‖edgeIntegrand s m k θ Y Z x y u q‖ ≤ entryDensity s m k θ x y u q * (2 * C) := by
  have hσ : 0 ≤ entryDensity s m k θ x y u q :=
    div_nonneg (hp _) (entryMass_pos hm hx hne u hq).le
  rw [edgeIntegrand, norm_mul, Real.norm_of_nonneg hσ]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) hσ
  rw [two_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hY).trans
    ((norm_sub_le _ _).trans (add_le_add (hZ y hy) (norm_entryMean_le hm hx hZ hy hne u hq)))

include hm hx in
theorem integrable_entryDensity (θ : ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hne : y ≠ x) :
    Integrable (Function.uncurry (entryDensity s m k θ x y))
      (biasMeasure.prod (volume.restrict (Set.Ioc 0 (m y)))) ∧
      ∀ u, IntegrableOn (entryDensity s m k θ x y u) (Set.Ioc 0 (m y)) := by
  obtain ⟨K, hK⟩ :=
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).exists_bound_of_continuous hk
  refine integrable_sections measurableSet_Ioc
    (measurable_entryDensity s m hk θ x y).stronglyMeasurable
    (integrable_const (K / m x)) fun u q hq => ?_
  have hσ : m x ≤ entryMass s m x y u q := by
    refine le_add_of_le_of_nonneg (single_le_sum (fun z hz => (hm z (mem_filter.mp hz).1).le)
      (mem_filter.mpr ⟨hx, ?_⟩)) hq.1.le
    exact (entryTime_self x u).trans_lt (entryTime_pos hne u)
  rw [entryDensity, norm_div, Real.norm_of_nonneg ((hm x hx).le.trans hσ)]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (hm x hx) hσ).trans
    (div_le_div_of_nonneg_right (hK _) (hm x hx).le)

include hm hx in
/-- Each entering term is jointly integrable in asymmetry and admitted mass.
No smoothness of the vector field on the finite support is used. -/
theorem integrable_edgeIntegrand [CompleteSpace E] (θ : ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (Z : ℝ → E) (hy : y ∈ s) (hne : y ≠ x)
    (hYm : StronglyMeasurable (fun u => Y u x y)) (hY : ∀ u, ‖Y u x y‖ ≤ 1) :
    Integrable (Function.uncurry (edgeIntegrand s m k θ Y Z x y))
      (biasMeasure.prod (volume.restrict (Set.Ioc 0 (m y)))) ∧
      ∀ u, IntegrableOn (edgeIntegrand s m k θ Y Z x y u) (Set.Ioc 0 (m y)) := by
  obtain ⟨z, _, hz⟩ := s.exists_max_image (fun w => ‖Z w‖) ⟨x, hx⟩
  have hd := integrable_entryDensity hm hx θ hk hs hne
  have hf := stronglyMeasurable_edgeIntegrand s m hk θ Z hYm
  have hl (u : Bias) (q : ℝ) (hq : q ∈ Set.Ioc 0 (m y)) :=
    norm_edgeIntegrand_le hm hx θ hp hz hy hne u (hY u) hq.1.le
  constructor
  · have hm' : ∀ᵐ p ∂biasMeasure.prod (volume.restrict (Set.Ioc 0 (m y))),
        p.2 ∈ Set.Ioc 0 (m y) :=
      (measurePreserving_snd (μ := biasMeasure)
        (ν := volume.restrict (Set.Ioc 0 (m y)))).quasiMeasurePreserving.ae
          (ae_restrict_mem measurableSet_Ioc)
    exact (hd.1.mul_const (2 * ‖Z z‖)).mono' hf.aestronglyMeasurable
      (hm'.mono fun p h => hl p.1 p.2 h)
  · intro u
    have hu : StronglyMeasurable (edgeIntegrand s m k θ Y Z x y u) :=
      hf.comp_measurable (g := fun q : ℝ => (u, q)) (measurable_const.prodMk measurable_id)
    exact (Integrable.mul_const (hd.2 u) (2 * ‖Z z‖)).mono' hu.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono (hl u))

private theorem integrable_entry_sum {g : ℝ → Bias → ℝ} (T : WithTop ℝ)
    (hg : ∀ y ∈ s, y ≠ x → Integrable (g y) biasMeasure) :
    Integrable (fun u => ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T, g y u)
      biasMeasure := by
  simp only [sum_filter]
  refine integrable_finsetSum _ fun y hy => ?_
  by_cases h : y = x
  · simp only [h, ne_eq, not_true_eq_false, false_and, ite_false]
    exact integrable_const _
  have hs : MeasurableSet {u : Bias | (entryTime x y u : WithTop ℝ) < T} := by
    cases T using WithTop.recTopCoe with
    | top => simp only [WithTop.coe_lt_top, Set.ofPred_true, MeasurableSet.univ]
    | coe =>
      simp only [WithTop.coe_lt_coe]
      exact measurableSet_lt (measurable_entryTime x y) measurable_const
  have hs' : MeasurableSet {u : Bias | y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T} := by
    rwa [show {u : Bias | y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T} =
      {u : Bias | (entryTime x y u : WithTop ℝ) < T} from
        Set.ext fun _ => and_iff_right h]
  refine ((hg y hy h).indicator hs').congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  split
  next hu => exact Set.indicator_of_mem hu _
  next hu => exact Set.indicator_of_notMem hu _

include hm hx in
theorem integrable_edgeAverage_sum [CompleteSpace E] (θ : ℝ) (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    (Z : ℝ → E) (hYm : ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y))
    (hY : ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1) :
    Integrable (fun u => ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
      ∫ q in Set.Ioc 0 (m y), edgeIntegrand s m k θ Y Z x y u q) biasMeasure := by
  refine integrable_entry_sum (g := fun y u =>
    ∫ q in Set.Ioc 0 (m y), edgeIntegrand s m k θ Y Z x y u q) T fun y hy h => ?_
  exact (integrable_edgeIntegrand hm hx θ hk hs hp Z hy h (hYm y hy h)
    (hY y hy h)).1.integral_prod_left

include hm hx in
theorem integrable_edgeMass_sum (θ : ℝ) (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) :
    Integrable (fun u => ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
      ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q) biasMeasure := by
  refine integrable_entry_sum (g := fun y u =>
    ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q) T fun y _ h => ?_
  exact (integrable_entryDensity hm hx θ hk hs h).1.integral_prod_left

include hm hx in
/-- Each increment has norm at most twice the bound on the field. The
density in this estimate is the same one as in the actual edge sum. -/
theorem norm_edgeAverage_le [CompleteSpace E] (θ : ℝ) (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ v, 0 ≤ k v)
    {Z : ℝ → E} (hZ : ∀ z ∈ s, ‖Z z‖ ≤ C)
    (hYm : ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y))
    (hY : ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1) :
    ‖edgeAverage s m k θ T Y Z x‖ ≤ edgeMass s m k θ T x * (2 * C) := by
  have hi := integrable_edgeAverage_sum hm hx θ T hk hs hp Z hYm hY
  have hd := integrable_edgeMass_sum hm hx θ T hk hs
  unfold edgeAverage edgeMass
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm
    (hd.mul_const _) fun u => ?_)
  dsimp only
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  obtain ⟨hys, hne, _⟩ := mem_filter.mp hy
  have hgi := (integrable_edgeIntegrand hm hx θ hk hs hp Z hys hne
    (hYm y hys hne) (hY y hys hne)).2 u
  have hdi := (integrable_entryDensity hm hx θ hk hs hne).2 u
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (Integrable.norm hgi) (Integrable.mul_const hdi _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun q hq => ?_))
  exact norm_edgeIntegrand_le hm hx θ hp hZ hys hne u (hY y hys hne u) hq.1.le

include hm hx in
/-- In particular the edge average of a field bounded by one is bounded
by two, independently of the mass ratios and of both cutoffs. -/
theorem norm_edgeAverage_le_two [CompleteSpace E] (hθ : 0 < θ) (hT : 0 < T)
    (hk : Continuous k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {Z : ℝ → E} (hZ : ∀ z ∈ s, ‖Z z‖ ≤ 1)
    (hYm : ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y))
    (hY : ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1) :
    ‖edgeAverage s m k θ T Y Z x‖ ≤ 2 := by
  have hh : 0 ≤ interiorAverage s m k θ T (fun _ => (1 : ℝ)) x := by
    rw [interiorAverage_one hm hx]
    exact integral_nonneg fun u => setIntegral_nonneg (measurableSet_lengthRange T)
      fun t ht => mul_nonneg (hp _) (div_nonneg hθ.le ht.1.le)
  have he := (le_add_of_nonneg_left hh).trans
    (interiorAverage_one_add_edgeMass_le_one hm hx hθ hT hk hs hp hone)
  exact (norm_edgeAverage_le hm hx θ T hk hs hp hZ hYm hY).trans
    ((mul_le_of_le_one_left (mul_nonneg zero_le_two zero_le_one) he).trans_eq (mul_one _))

end RemovableSingularityLean.OrderedLine
