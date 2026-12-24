/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.DyadicOscillation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Tactic.Linarith

/-!
# Reduction of the second endpoint term to the dyadic square function

Appendix. We prove measurability on the
mass axis and sum the dyadic estimate with nonnegative extended integrals.
This reduction does not presuppose the Fourier estimate `l:osc`.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E} {ξ : ℝ} {j : ℤ}

omit [CompleteSpace E] in
private theorem continuous_integral_ends (hf : ∀ a b, IntervalIntegrable f volume a b)
    {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => ∫ t in a z..b z, f t) := by
  have hp := intervalIntegral.continuous_primitive hf 0
  refine ((hp.comp hb).sub (hp.comp ha)).congr (fun z => ?_)
  exact sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals (hf 0 (a z)) (hf (a z) (b z))).symm

private theorem dyadicValues_section (hf : ∀ a b, IntervalIntegrable f volume a b)
    {A : E} (hA : A ∈ dyadicValues f ξ j) :
    ∃ g : ℝ → E, Continuous g ∧ g ξ = A ∧ ∀ x, g x ∈ dyadicValues f x j := by
  rcases hA with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · exact ⟨fun x => avgPlus f x d, continuous_const.smul
      (continuous_integral_ends hf continuous_id (continuous_id.add continuous_const)),
      rfl, fun _ => Or.inl ⟨d, hd, rfl⟩⟩
  · exact ⟨fun x => avgMinus f x d, continuous_const.smul
      (continuous_integral_ends hf (continuous_id.sub continuous_const) continuous_id),
      rfl, fun _ => Or.inr ⟨d, hd, rfl⟩⟩

theorem lowerSemicontinuous_dyadicOsc (hf : ∀ a b, IntervalIntegrable f volume a b) (j : ℤ) :
    LowerSemicontinuous (fun ξ => dyadicOsc f ξ j) := by
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun r =>
    isOpen_iff_forall_mem_open.mpr fun ξ hξ => ?_
  change r < dyadicOsc f ξ j at hξ
  have hex : ∃ A ∈ dyadicValues f ξ j, ∃ B ∈ dyadicValues f ξ j, r < ‖A - B‖ := by
    by_contra! h
    have hn : (dyadicValues f ξ j).Nonempty :=
      ⟨_, Or.inl ⟨_, (dyadic_endpoints j).1, rfl⟩⟩
    exact hξ.not_ge (Metric.diam_le_of_forall_dist_le_of_nonempty hn fun A hA B hB =>
      by rw [dist_eq_norm]; exact h A hA B hB)
  obtain ⟨A, hA, B, hB, h⟩ := hex
  obtain ⟨g, hg, rfl, hg'⟩ := dyadicValues_section hf hA
  obtain ⟨p, hp, rfl, hp'⟩ := dyadicValues_section hf hB
  exact ⟨{x | r < ‖g x - p x‖}, fun x hx =>
    (show r < ‖g x - p x‖ from hx).trans_le (norm_sub_le_dyadicOsc hf (hg' x) (hp' x)),
    isOpen_lt continuous_const (hg.sub hp).norm, h⟩

theorem measurable_dyadicOsc (hf : ∀ a b, IntervalIntegrable f volume a b) (j : ℤ) :
    Measurable (fun ξ => dyadicOsc f ξ j) :=
  measurable_of_Ioi fun _ =>
    (lowerSemicontinuous_iff_isOpen_preimage.mp (lowerSemicontinuous_dyadicOsc hf j) _).measurableSet

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x : ℝ} {u : Bias}

/-- The second right-entry contribution extended by zero off all mass-cell
interiors, with the same endpoint convention as `rightEdgeMassForm`. -/
@[expose] noncomputable def rightPartTwoMass (s : Finset ℝ) (m k : ℝ → ℝ) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (u : Bias) (ξ : ℝ) : ℝ :=
  ∑ x ∈ s, (Set.Ioo (massStart s m x) (massStart s m x + m x)).indicator
    (rightPartTwo s m k θ T Y Z u x) ξ

theorem measurable_rightPartTwo (s : Finset ℝ) (m : ℝ → ℝ) (hk : Continuous k) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (u : Bias) (x : ℝ) :
    Measurable (rightPartTwo s m k θ T Y Z u x) := by
  let f := massStep s m Z
  have hf : ∀ a b, IntervalIntegrable f volume a b :=
    fun _ _ => (integrable_massStep s m Z).intervalIntegrable
  unfold rightPartTwo
  refine Finset.measurable_fun_sum _ fun y _ => ?_
  let ℓ := leftSpan s m x y u
  let g := fun ξ => entryKernel k θ (entryTime x y u) (ℓ ξ) (Y u x y)
  let F := fun p : ℝ × ℝ => edgePartTwo f p.1 (ℓ p.1) (g p.1) p.2
  let B := {p : ℝ × ℝ | p.2 ∈ entryBand s m y p.1}
  have hl : Continuous (fun p : ℝ × ℝ => ℓ p.1) := continuous_fst.sub continuous_const
  have hr : Measurable (fun p : ℝ × ℝ => rightBase s m y p.1) :=
    measurable_const.sub measurable_fst
  have hB : MeasurableSet B :=
    (measurableSet_le hr measurable_snd).inter
      (measurableSet_lt measurable_snd (hr.add measurable_const))
  have ha : StronglyMeasurable (fun p : ℝ × ℝ => avgPlus f p.1 p.2) :=
    measurable_snd.inv.stronglyMeasurable.smul
      (continuous_integral_ends hf continuous_fst (continuous_fst.add continuous_snd)).stronglyMeasurable
  have hb : StronglyMeasurable (fun p : ℝ × ℝ => avgMinus f p.1 (ℓ p.1)) :=
    hl.measurable.inv.stronglyMeasurable.smul
      (continuous_integral_ends hf (continuous_fst.sub hl) continuous_fst).stronglyMeasurable
  have hσ := measurable_snd.add hl.measurable
  have hg : StronglyMeasurable (fun p : ℝ × ℝ => g p.1 p.2) :=
    ((hk.measurable.comp (hσ.log.neg.sub measurable_const)).mul
      (measurable_snd.div hσ)).stronglyMeasurable.smul stronglyMeasurable_const
  have hF : Measurable F := ((hl.measurable.div hσ).mul
    (hg.inner (𝕜 := ℝ) (ha.sub hb)).measurable).div measurable_snd
  have h := (hF.stronglyMeasurable.indicator hB).integral_prod_right' (ν := volume)
  refine Eq.mp (congrArg Measurable ?_) h.measurable
  funext ξ
  change (∫ d, B.indicator F (ξ, d)) = ∫ d in entryBand s m y ξ, F (ξ, d)
  rw [← integral_indicator (s := entryBand s m y ξ) measurableSet_Ico]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => rfl)

theorem measurable_rightPartTwoMass (s : Finset ℝ) (m : ℝ → ℝ) (hk : Continuous k) (θ : ℝ)
    (T : WithTop ℝ) (Y : Bias → ℝ → ℝ → E) (Z : ℝ → E) (u : Bias) :
    Measurable (rightPartTwoMass s m k θ T Y Z u) :=
  Finset.measurable_fun_sum _ fun x _ =>
    (measurable_rightPartTwo s m hk θ T Y Z u x).indicator measurableSet_Ioo

private theorem eLpNorm_sq_eq_lintegral {g : ℝ → ℝ} (hg : Measurable g) :
    eLpNorm g 2 volume ^ 2 = ∫⁻ ξ, ENNReal.ofReal (g ξ ^ 2) := by
  rw [← ENNReal.rpow_natCast,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
  have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [he, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

variable {L J θ C : ℝ} (hm : ∀ z ∈ s, 0 < m z)
  (hu : ∀ x ∈ s, Set.InjOn (fun z => entryTime x z u) s)

include hm hu in
theorem rightPartTwoMass_sq_le (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ z, 0 ≤ k z)
    (hone : ∫ t, k t = 1) (hθ : 0 < θ) (hK : ∀ z, k z ≤ C / J)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ x ∈ s, ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1) (Z : ℝ → E)
    (ξ : ℝ) :
    ENNReal.ofReal (rightPartTwoMass s m k θ T Y Z u ξ ^ 2) ≤
      ENNReal.ofReal (C / J * 32) * ∑' i : ℤ,
        ENNReal.ofReal (dyadicOsc (massStep s m Z) ξ i ^ 2) := by
  unfold rightPartTwoMass
  by_cases h : ∃ x ∈ s, ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x)
  · obtain ⟨x, hx, hξ⟩ := h
    rw [sum_eq_single_of_mem x hx, Set.indicator_of_mem hξ]
    · obtain ⟨a, b, he⟩ :=
        rightPartTwo_sq_le hm hx hξ (hu x hx) T hk hs hp hone hθ hK Y (hY x hx) Z
      refine (ENNReal.ofReal_le_ofReal he).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg ((hp 0).trans (hK 0)) (by norm_num)),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact mul_le_mul_right (sum_le_tsum (Icc a b)) _
    · intro y hy hne
      refine Set.indicator_of_notMem (fun hy' => ?_) _
      rcases hne.lt_or_gt with h | h
      · exact hy'.2.not_ge ((massStart_add_le hm hy h).trans hξ.1.le)
      · exact hξ.2.not_ge ((massStart_add_le hm hx h).trans hy'.1.le)
  · rw [sum_eq_zero (fun x hx => Set.indicator_of_notMem (fun hξ => h ⟨x, hx, hξ⟩) _)]
    simp

include hm hu in
/-- The squared `L²` norm of the second contribution is bounded by the
sum in `l:osc` with factor `32 C₀/J`. This holds for each asymmetry off
the finite exceptional set and both finite and infinite cutoffs. -/
theorem eLpNorm_rightPartTwoMass_sq_le (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ z, 0 ≤ k z)
    (hone : ∫ t, k t = 1) (hθ : 0 < θ) (hK : ∀ z, k z ≤ C / J)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ x ∈ s, ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1) (Z : ℝ → E) :
    eLpNorm (rightPartTwoMass s m k θ T Y Z u) 2 volume ^ 2 ≤
      ENNReal.ofReal (C / J * 32) * ∑' i : ℤ,
        eLpNorm (fun ξ => dyadicOsc (massStep s m Z) ξ i) 2 volume ^ 2 := by
  have hf := integrable_massStep s m Z
  have hω := measurable_dyadicOsc (fun _ _ => hf.intervalIntegrable)
  rw [eLpNorm_sq_eq_lintegral (measurable_rightPartTwoMass s m hk θ T Y Z u)]
  refine (lintegral_mono (rightPartTwoMass_sq_le hm hu T hk hs hp hone hθ hK Y hY Z)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_tsum (fun i => ((hω i).pow_const 2).ennreal_ofReal.aemeasurable)]
  exact congrArg (ENNReal.ofReal (C / J * 32) * ·)
    (tsum_congr fun i => (eLpNorm_sq_eq_lintegral (hω i)).symm)

end RemovableSingularityLean.OrderedLine
