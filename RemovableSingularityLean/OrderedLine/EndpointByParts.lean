/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.KernelDyadic
public import RemovableSingularityLean.OrderedLine.VariationIntegral
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two bounds on each dyadic interval for the first endpoint term

Appendix. In mass coordinates the field is constant off
a finite collection of boundaries. This permits integration by parts
on the entire dyadic interval, including all jumps of the entry kernel.
-/

public section

open Finset MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace Topology

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E]
variable {s : Finset ℝ} {m : ℝ → ℝ} {x ξ d r t : ℝ} {j : ℤ}

private theorem continuousAt_massStep_add (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) (ξ : ℝ) :
    ∃ B : Finset ℝ, ∀ d ∉ B, ContinuousAt (massStep s m Z) (ξ + d) := by
  let L := fun x => massStart s m x - ξ
  let R := fun x => massStart s m x + m x - ξ
  refine ⟨s.image L ∪ s.image R, fun d hd => ?_⟩
  have ha (x : ℝ) (hx : x ∈ s) : ξ + d ≠ massStart s m x := by
    intro he
    exact hd (mem_union.mpr (Or.inl (mem_image.mpr ⟨x, hx, by unfold L; linarith⟩)))
  have hb (x : ℝ) (hx : x ∈ s) : ξ + d ≠ massStart s m x + m x := by
    intro he
    exact hd (mem_union.mpr (Or.inr (mem_image.mpr ⟨x, hx, by unfold R; linarith⟩)))
  let F := fun x => (massCell s m x).indicator (fun _ => Z x)
  have hc (x : ℝ) (hx : x ∈ s) : ContinuousAt (F x) (ξ + d) := by
    rcases (ha x hx).lt_or_gt with h | h
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (Set.indicator_of_notMem (fun he : y ∈ massCell s m x => hy.not_ge he.1) _).symm
    rcases (hb x hx).lt_or_gt with h' | h'
    · refine (continuousAt_const (y := Z x)).congr ?_
      filter_upwards [Ioo_mem_nhds h h'] with y hy
      exact (Set.indicator_of_mem (Set.Ioo_subset_Ico_self hy) (fun _ => Z x)).symm
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact (Set.indicator_of_notMem (fun he : y ∈ massCell s m x => he.2.not_ge hy.le) _).symm
  have hs (r : Finset ℝ) (hr : r ⊆ s) : ContinuousAt (fun y => ∑ x ∈ r, F x y) (ξ + d) := by
    induction r using Finset.induction_on with
    | empty => simpa only [sum_empty] using (continuousAt_const (x := ξ + d) (y := (0 : E)))
    | insert x r hxr ih =>
      simp only [sum_insert hxr]
      exact (hc x (hr (mem_insert_self _ _))).add (ih ((subset_insert _ _).trans hr))
  exact hs s (Subset.refl _)

variable [InnerProductSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {K : ℝ}

private theorem avgPlus_continuousOn (hf : Integrable f) (ξ : ℝ) (j : ℤ) :
    ContinuousOn (avgPlus f ξ) (dyadic j) := by
  have hp := intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) ξ
  exact ((continuousOn_id (s := dyadic j)).inv₀ (fun _ hd => (dyadic_pos hd).ne')).smul
    (hp.comp (continuous_const.add continuous_id)).continuousOn

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem translated_integrable (hf : Integrable f) (ξ : ℝ) (hrt : r ≤ t) :
    IntegrableOn (fun s => f (ξ + s)) (Set.Ioc r t) := by
  have h := (hf.intervalIntegrable (a := r + ξ) (b := t + ξ)).comp_add_left ξ
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp h

private theorem integrable_avgPlus_derivative (hf : Integrable f) (ξ : ℝ) (j : ℤ) :
    IntegrableOn (fun d => d⁻¹ • (f (ξ + d) - avgPlus f ξ d))
      (Set.Ioc (2 ^ j) (2 ^ (j + 1))) := by
  have h := (dyadic_endpoints j).1
  have ha := translated_integrable hf ξ h.2
  have hb : IntegrableOn (avgPlus f ξ) (Set.Ioc (2 ^ j) (2 ^ (j + 1))) :=
    (avgPlus_continuousOn hf ξ j).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine Integrable.bdd_smul (ha.sub hb) ((2 : ℝ) ^ j)⁻¹
    (measurable_id'.inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (dyadic_pos (Set.Ioc_subset_Icc_self hd)).le)]
  simpa only [one_div] using one_div_le_one_div_of_le (dyadic_pos h) hd.1.le

omit [CompleteSpace E] in
private theorem integrable_inner_bounded {a b : ℝ} (hi : IntegrableOn f (Set.Ioc a b))
    (hv : BoundedVariationOn g Set.univ) (hg : ∀ d ∈ Set.Icc a b, ‖g d‖ ≤ K) :
    IntegrableOn (fun d => ⟪g d, f d⟫_ℝ) (Set.Ioc a b) := by
  refine ((Integrable.norm hi).const_mul K).mono'
    (hv.stronglyMeasurable.aestronglyMeasurable.inner (Integrable.aestronglyMeasurable hi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hg d (Set.Ioc_subset_Icc_self hd)) (norm_nonneg _))

/-- The oscillation bound on one dyadic interval of the first term.
The bounded variation kernel may have jumps anywhere inside it. -/
theorem norm_integral_edgePartOne_le_osc (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E)
    (ξ : ℝ) (j : ℤ) (hv : BoundedVariationOn g Set.univ)
    (hg : ∀ d ∈ dyadic j, ‖g d‖ ≤ K) :
    ‖∫ d in Set.Ioc (2 ^ j) (2 ^ (j + 1)), edgePartOne (massStep s m Z) ξ g d‖ ≤
      dyadicCost g j * dyadicOsc (massStep s m Z) ξ j := by
  let f := massStep s m Z
  let a := (2 : ℝ) ^ j
  let b := (2 : ℝ) ^ (j + 1)
  have hf : Integrable f := integrable_massStep s m Z
  have hω : 0 ≤ dyadicOsc f ξ j := Metric.diam_nonneg
  have ha := (dyadic_endpoints j).1
  have hb := (dyadic_endpoints j).2
  have hsub : ‖g b‖ ≤ sSup ((fun d => ‖g d‖) '' dyadic j) :=
    le_csSup ⟨K, by rintro _ ⟨d, hd, rfl⟩; exact hg d hd⟩ (Set.mem_image_of_mem _ hb)
  let H := fun d => avgPlus f ξ d - avgPlus f ξ a
  let h := fun d => d⁻¹ • (f (ξ + d) - avgPlus f ξ d)
  have he : edgePartOne f ξ g = fun d => ⟪g d, h d⟫_ℝ := by
    funext d
    rw [edgePartOne, div_eq_inv_mul]
    exact (real_inner_smul_right _ _ _).symm
  have hi := integrable_avgPlus_derivative hf ξ j
  obtain ⟨B, hc⟩ := continuousAt_massStep_add s m Z ξ
  change ‖∫ d in Set.Ioc a b, edgePartOne f ξ g d‖ ≤ _
  rw [he]
  refine le_trans (norm_integral_inner_le_variation_of_deriv (H := H) ha.2
    (hv.mono (Set.subset_univ _)) hi (integrable_inner_bounded hi hv hg)
    ((avgPlus_continuousOn hf ξ j).sub continuousOn_const) B ?_ ?_ (sub_self _))
    (mul_le_mul_of_nonneg_right (add_le_add_right hsub _) hω)
  · intro d hd hB
    exact hasDerivAt_avgPlus_sub f hf ξ a (dyadic_pos (Set.Ioo_subset_Icc_self hd)) (hc d hB)
  · intro d hd
    exact norm_sub_le_dyadicOsc (fun _ _ => hf.intervalIntegrable)
      (Or.inl ⟨_, hd, rfl⟩) (Or.inl ⟨_, ha, rfl⟩)

variable {M : ℝ}

/-- The absolute estimate on one interval. The parameter `M` can be any
bound for all the one-sided averages at this mass coordinate. -/
theorem norm_integral_edgePartOne_le_mean (hf : Integrable f) (j : ℤ)
    (hK : 0 ≤ K) (hg : ∀ d ∈ dyadic j, ‖g d‖ ≤ K)
    (hM : ∀ d : ℝ, 0 < d → (∫ t in Set.Ioc 0 d, ‖f (ξ + t)‖) ≤ d * M) :
    ‖∫ d in Set.Ioc (2 ^ j) (2 ^ (j + 1)), edgePartOne f ξ g d‖ ≤ 3 * K * M := by
  let a := (2 : ℝ) ^ j
  let b := (2 : ℝ) ^ (j + 1)
  have ha : 0 < a := dyadic_pos (dyadic_endpoints j).1
  have hb : 0 < b := dyadic_pos (dyadic_endpoints j).2
  have hab : a ≤ b := (dyadic_endpoints j).1.2
  have he : b = 2 * a := by
    unfold a b
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  have hmean (d : ℝ) (hd : 0 < d) : ‖avgPlus f ξ d‖ ≤ M := by
    rw [avgPlus_eq, intervalIntegral.integral_of_le hd.le, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_le_iff₀ hd]
    exact (norm_integral_le_integral_norm _).trans (hM d hd)
  have hi := Integrable.norm (translated_integrable hf ξ hab)
  have hc : IntegrableOn (fun _ => M) (Set.Ioc a b) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hpt (d : ℝ) (hd : d ∈ Set.Ioc a b) :
      ‖edgePartOne f ξ g d‖ ≤ K / a * (‖f (ξ + d)‖ + M) := by
    have hd' := ha.trans hd.1
    rw [edgePartOne, norm_div, Real.norm_of_nonneg hd'.le, div_mul_eq_mul_div]
    refine div_le_div₀ (mul_nonneg hK (add_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans (hmean d hd')))) ?_ ha hd.1.le
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hg d (Set.Ioc_subset_Icc_self hd))
        ((norm_sub_le _ _).trans (add_le_add_right (hmean d hd') _)) (norm_nonneg _) hK)
  have hs : (∫ d in Set.Ioc a b, ‖f (ξ + d)‖) ≤ b * M := by
    have h := hM b hb
    rw [← Set.Ioc_union_Ioc_eq_Ioc ha.le hab, setIntegral_union
      (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (Integrable.norm (translated_integrable hf ξ ha.le)) hi] at h
    exact (le_add_of_nonneg_left (integral_nonneg (fun _ => norm_nonneg _))).trans h
  refine le_trans (norm_integral_le_of_norm_le
    ((hi.add hc).const_mul (K / a)) ((ae_restrict_mem measurableSet_Ioc).mono hpt)) ?_
  rw [integral_const_mul]
  change K / a * (∫ d in Set.Ioc a b, ‖f (ξ + d)‖ + M) ≤ _
  rw [integral_add hi hc, setIntegral_const, volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hs _) (div_nonneg hK ha.le)).trans_eq ?_
  rw [he]
  field_simp
  ring

/-! ## Cubic interpolation without fractional powers -/

private theorem sum_sq_le_weighted (I : Finset ℤ) (p w : ℤ → ℝ)
    (hw : ∀ j ∈ I, 0 ≤ w j) (hz : ∀ j ∈ I, w j = 0 → p j = 0) :
    (∑ j ∈ I, p j) ^ 2 ≤ (∑ j ∈ I, w j) * ∑ j ∈ I, p j ^ 2 / w j := by
  have he (j : ℤ) (hj : j ∈ I) : √(w j) * (p j / √(w j)) = p j := by
    rcases (hw j hj).eq_or_lt with h | h
    · rw [hz j hj h.symm, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne'
  have h := sum_mul_sq_le_sq_mul_sq I (fun j => √(w j)) (fun j => p j / √(w j))
  rw [sum_congr rfl he, sum_congr rfl (fun j hj => Real.sq_sqrt (hw j hj)),
    sum_congr rfl (fun j hj => show (p j / √(w j)) ^ 2 = p j ^ 2 / w j by
      rw [div_pow, Real.sq_sqrt (hw j hj)])] at h
  exact h

theorem dyadic_interpolation_cube (I : Finset ℤ) (p b ω : ℤ → ℝ)
    (hp : ∀ j ∈ I, 0 ≤ p j) (hb : ∀ j ∈ I, 0 ≤ b j) (hK : 0 ≤ K)
    (h₁ : ∀ j ∈ I, p j ≤ K) (h₂ : ∀ j ∈ I, p j ≤ b j * ω j) :
    (∑ j ∈ I, p j) ^ 3 ≤ K * (∑ j ∈ I, b j) ^ 2 * ∑ j ∈ I, ω j ^ 2 := by
  have hz (j : ℤ) (hj : j ∈ I) (h : b j = 0) : p j = 0 := by
    have h' := h₂ j hj
    rw [h, zero_mul] at h'
    exact h'.antisymm (hp j hj)
  let q := fun j => p j ^ 2 / b j
  have h₃ := sum_sq_le_weighted I p b hb hz
  have h₄ := sum_sq_le_weighted I q p hp
    (by intro j _ hj; simp only [q, hj, zero_pow (by decide : 2 ≠ 0), zero_div])
  have h₅ : (∑ j ∈ I, q j ^ 2 / p j) ≤ K * ∑ j ∈ I, ω j ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h : p j ^ 3 ≤ K * (b j * ω j) ^ 2 := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul (h₁ j hj) (pow_le_pow_left₀ (hp j hj) (h₂ j hj) 2) (sq_nonneg _) hK
    rcases (hp j hj).eq_or_lt with h' | h'
    · rw [← h', div_zero]
      exact mul_nonneg hK (sq_nonneg _)
    have h'' := (hb j hj).lt_of_ne (by intro he; exact h'.ne' (hz j hj he.symm))
    unfold q
    field_simp
    linarith only [h]
  rcases (sum_nonneg hp).eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (mul_nonneg hK (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
  apply (mul_le_mul_iff_right₀ h).mp
  have h₆ := pow_le_pow_left₀ (sq_nonneg _) h₃ 2
  rw [mul_pow] at h₆
  have h₇ := mul_le_mul_of_nonneg_left
    (h₄.trans (mul_le_mul_of_nonneg_left h₅ h.le)) (sq_nonneg (∑ j ∈ I, b j))
  unfold q at h₇
  linarith only [h₆, h₇]

/-- The finite-scale interpolation estimate in `l:oned` for step data.
It combines the two dyadic bounds without a loss at either end. -/
theorem sum_edgePartOne_cube_le (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E)
    (I : Finset ℤ) (hv : BoundedVariationOn g Set.univ)
    (hK : 0 ≤ K) (hg : ∀ d, ‖g d‖ ≤ K) (hMn : 0 ≤ M)
    (hM : ∀ d : ℝ, 0 < d → (∫ t in Set.Ioc 0 d, ‖massStep s m Z (ξ + t)‖) ≤ d * M) :
    ‖∑ j ∈ I, ∫ d in Set.Ioc (2 ^ j) (2 ^ (j + 1)), edgePartOne (massStep s m Z) ξ g d‖ ^ 3 ≤
      3 * K * M * (∑ j ∈ I, dyadicCost g j) ^ 2 *
        ∑ j ∈ I, dyadicOsc (massStep s m Z) ξ j ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 3).trans ?_
  exact dyadic_interpolation_cube I _ _ _ (fun _ _ => norm_nonneg _)
    (fun j _ => dyadicCost_nonneg hv j) (by positivity)
    (fun j _ => norm_integral_edgePartOne_le_mean (integrable_massStep s m Z)
      j hK (fun d _ => hg d) hM)
    (fun j _ => norm_integral_edgePartOne_le_osc s m Z ξ j hv (K := K) (fun d _ => hg d))

private theorem exists_cover {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ a b : ℤ, ∀ d ∈ Set.Icc r t, ∃ j ∈ Icc a b, d ∈ Set.Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)) := by
  obtain ⟨a, ha⟩ := exists_mem_Ioc_zpow hr (by norm_num : (1 : ℝ) < 2)
  obtain ⟨b, hb⟩ := exists_mem_Ioc_zpow ht (by norm_num : (1 : ℝ) < 2)
  refine ⟨a, b, fun d hd => ?_⟩
  obtain ⟨j, hj⟩ := exists_mem_Ioc_zpow (hr.trans_le hd.1) (by norm_num : (1 : ℝ) < 2)
  have he := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (ha.1.trans_le (hd.1.trans hj.2))
  have he' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    (hj.1.trans_le (hd.2.trans hb.2))
  exact ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, hj⟩

private theorem integral_eq_dyadic_sum {F : ℝ → ℝ} (hi : Integrable F)
    (hr : 0 < r) (ht : 0 < t) (hs : ∀ d, F d ≠ 0 → d ∈ Set.Icc r t) :
    ∃ I : Finset ℤ, (∫ d, F d) =
      ∑ j ∈ I, ∫ d in Set.Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1)), F d := by
  obtain ⟨a, b, hcover⟩ := exists_cover hr ht
  let D := fun j : ℤ => Set.Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1))
  have hs' (i j : ℤ) (h : i < j) : Disjoint (D i) (D j) :=
    Set.Ioc_disjoint_Ioc_of_le
      (zpow_le_zpow_right₀ (by norm_num) (by omega : i + 1 ≤ j))
  have hp : (Icc a b : Set ℤ).PairwiseDisjoint D := by
    intro i _ j _ hne
    exact hne.lt_or_gt.elim (hs' i j) (fun h => (hs' j i h).symm)
  refine ⟨Icc a b, ?_⟩
  change _ = ∑ j ∈ Icc a b, ∫ d in D j, F d
  rw [← integral_biUnion_finset (s := D) _ (fun _ _ => measurableSet_Ioc) hp
    (fun _ _ => hi.integrableOn)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun d hd => ?_).symm
  by_contra hn
  obtain ⟨j, hj, h⟩ := hcover d (hs d hn)
  exact hd (Set.mem_iUnion₂.mpr ⟨j, hj, h⟩)

variable {u : Bias} {L J θ θmin C₀ C₁ : ℝ} {k : ℝ → ℝ}

/-- The cubic bound for the actual first term. Its right side uses a
finite square sum of the oscillations and any bound on the one-sided
maximal function at the point. -/
theorem integral_edgePartOne_cube_le (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s)
    (hξ : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x))
    (hu : Set.InjOn (fun z => entryTime x z u) s)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) (hK : ∀ v, k v ≤ C₀ / J)
    (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J) (hJ : 1 ≤ J) (hC : 0 ≤ C₁)
    (hθ : 0 < θmin) (hmin : θmin ≤ θ) (T : WithTop ℝ)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1)
    (hLip : ∀ y ∈ s, ∀ z ∈ s, x < y → x < z →
      ‖Y u x y - Y u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)|)
    (Z : ℝ → E) (hMn : 0 ≤ M)
    (hM : ∀ d : ℝ, 0 < d → (∫ t in Set.Ioc 0 d, ‖massStep s m Z (ξ + t)‖) ≤ d * M) :
    ∃ I : Finset ℤ,
      ‖∫ d, edgePartOne (massStep s m Z) ξ (rightKernel s m k θ T Y u x ξ) d‖ ^ 3 ≤
        3 * (C₀ / J) * M * (2 * (3 * C₀ + 2 * C₀ * (1 + C₁ / θmin)) + 2) ^ 2 *
          ∑ j ∈ I, dyadicOsc (massStep s m Z) ξ j ^ 2 := by
  let G := rightKernel s m k θ T Y u x ξ
  let F := edgePartOne (massStep s m Z) ξ G
  have hi : Integrable F := (rightEdgeAtMass_eq_integral_add hm hx hξ hk.continuous θ T Y Z u).1
  have hsupp (d : ℝ) (hne : F d ≠ 0) :
      d ∈ Set.Icc (massStart s m x + m x - ξ) (∑ y ∈ s, m y) := by
    have hr : d ∈ rightRange s m x u T ξ := by
      by_contra hn
      apply hne
      unfold F G
      rw [edgePartOne, rightKernel_eq_zero hn, inner_zero_left, zero_div]
    refine ⟨sub_le_iff_le_add'.mpr (rightRange_lower hm hx hr), ?_⟩
    obtain ⟨y, hy, hd⟩ := hr
    have hpos : 0 ≤ massStart s m x :=
      sum_nonneg fun z hz => (hm z (mem_filter.mp hz).1).le
    exact (le_add_of_nonneg_left (hpos.trans hξ.1.le)).trans
      ((mem_entryBand_iff.mp hd).2.le.trans
        ((massStart_add_le hm (mem_filter.mp hy).1 (lt_add_one y)).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z hz _ => (hm z hz).le)))
  obtain ⟨I, he⟩ := integral_eq_dyadic_sum hi (sub_pos.mpr hξ.2) (sum_pos hm ⟨_, hx⟩) hsupp
  have hV := eVariationOn_rightKernel_le hm hx hξ hk hs hp hK hder hJ hC hθ hmin T Y hY hLip
  have hv : BoundedVariationOn G Set.univ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  obtain ⟨hS, hsum⟩ := summable_dyadicCost_rightKernel hm hx hξ hu hk hs hp hone hK
    hder hJ hC hθ hmin T Y hY hLip
  have hK' := (hp 0).trans (hK 0)
  refine ⟨I, ?_⟩
  change ‖∫ d, F d‖ ^ 3 ≤ _
  rw [he]
  refine (sum_edgePartOne_cube_le s m Z I hv hK'
    (norm_rightKernel_le hm hx hξ hp hK θ T Y hY) hMn hM).trans ?_
  have hsup := (hS.sum_le_tsum I (fun i _ => dyadicCost_nonneg hv i)).trans hsum
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun i _ => dyadicCost_nonneg hv i) hsup 2) (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)

end RemovableSingularityLean.OrderedLine
