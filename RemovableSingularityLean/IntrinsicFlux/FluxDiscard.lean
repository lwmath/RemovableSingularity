/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-!
# Removing the exceptional starts of a turn

§5. Take a measurable subset on which all the
simultaneous almost-everywhere properties hold. The discarded
weight is charged to the radial tails and the squared defect.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

private theorem flux_bad_weight {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {w : ℝ≥0∞} (hw : E δ ≤ w) (a : ℝ) :
    E (a^2 / s^2) ≤ (E δ)⁻¹^2 * (E |a| * w / E s)^2 := by
  have he : E (a^2/s^2) = (E |a| / E s)^2 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow hs.le,
      ← sq_abs a,ENNReal.ofReal_pow (abs_nonneg _),div_eq_mul_inv,div_eq_mul_inv,mul_pow,
      sq (E s),sq (E s)⁻¹,ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top)
        (.inl ENNReal.ofReal_ne_top)]
  rw [he,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hc : 1 ≤ (E δ)⁻¹ * w := by
    rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hw _
  rw [div_eq_mul_inv,div_eq_mul_inv]
  refine (le_mul_of_one_le_left' hc).trans_eq ?_
  ac_rfl

theorem flux_discard {Ω S H : Set E3} {μ : Measure E3} {f s : E3 → ℝ} {w : E3 → ℝ≥0∞}
    {δ : ℝ} (hδ : 0 < δ) (hΩ : MeasurableSet Ω) (hS : Ω ⊆ S) (hH : MeasurableSet H)
    (hμ : ∀ᵐ x ∂μ, x ∈ Ω) (hw : AEMeasurable w μ)
    (hW : AEMeasurable (fun x => (E |f x| * w x / E (s x))^2) μ)
    {P : E3 → Prop} (hp : ∀ᵐ x ∂μ, x ∈ closure {y ∈ S | f y ≠ 0} → 0 < s x ∧ P x) :
    let v := fun x => E (f x ^ 2 / s x ^ 2)
    ∃ G : Set E3, MeasurableSet G ∧
      (∀ x ∈ G, x ∈ Ω ∧ x ∈ closure {y ∈ S | f y ≠ 0} ∧ x ∈ H ∧
        w x < E δ ∧ 0 < s x ∧ P x) ∧
      (∫⁻ x in Gᶜ, v x ∂μ) ≤ (∫⁻ x, Hᶜ.indicator v x ∂μ) +
        (E δ)⁻¹^2 * ∫⁻ x, (E |f x| * w x / E (s x))^2 ∂μ := by
  intro v
  let L := closure {y ∈ S | f y ≠ 0}
  have hh : ∀ᵐ x ∂μ, w x = hw.mk w x ∧ (x ∈ L → 0 < s x ∧ P x) :=
    hw.ae_eq_mk.and hp
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hh)
  let G := (Ω ∩ L ∩ H ∩ {x | hw.mk w x < E δ}) \ N
  have hg : MeasurableSet G := (((hΩ.inter isClosed_closure.measurableSet).inter hH).inter
    (measurableSet_lt hw.measurable_mk measurable_const)).diff hm
  have he (x) (hx : x ∉ N) : w x = hw.mk w x ∧ (x ∈ L → 0 < s x ∧ P x) :=
    not_not.mp fun h => hx (hN h)
  refine ⟨G,hg,?_,?_⟩
  · rintro x ⟨⟨⟨⟨hx,hl⟩,hr⟩,hw'⟩,hn⟩
    exact ⟨hx,hl,hr,(he x hn).1.trans_lt hw',(he x hn).2 hl⟩
  have hc : AEMeasurable (fun x => (E δ)⁻¹^2 * (E |f x| * w x / E (s x))^2) μ :=
    aemeasurable_const.mul hW
  rw [← lintegral_indicator hg.compl,← lintegral_const_mul' _ _
    (by finiteness : (E δ)⁻¹^2 ≠ ⊤),← lintegral_add_right' _ hc]
  refine lintegral_mono_ae ?_
  filter_upwards [hμ,show ∀ᵐ x ∂μ, x ∉ N from ae_iff.mpr (by simpa using hz)] with x hx hn
  by_cases hg' : x ∈ G
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hg')]
    exact zero_le
  rw [indicator_of_mem (mem_compl hg')]
  by_cases ht : x ∈ H
  · by_cases hf : f x = 0
    · simp [v,hf]
    have hl : x ∈ L := subset_closure ⟨hS hx,hf⟩
    have hu : E δ ≤ w x := le_of_not_gt fun h =>
      hg' ⟨⟨⟨⟨hx,hl⟩,ht⟩,(he x hn).1.symm.trans_lt h⟩,hn⟩
    exact (flux_bad_weight ((he x hn).2 hl).1 hδ hu _).trans (le_add_of_nonneg_left bot_le)
  rw [indicator_of_mem (mem_compl ht)]
  exact le_add_of_nonneg_right bot_le

end RemovableSingularityLean.IntrinsicFlux
