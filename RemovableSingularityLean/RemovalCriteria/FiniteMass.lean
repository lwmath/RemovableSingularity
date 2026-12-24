/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.Wulff

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite Wulff mass and removal of the cutoffs

Measure-theoretic steps in the proof of `wulff`, §3. The ambient
variable can carry both position and tangent plane. The endpoint bound is
needed for just one fixed outer cutoff. Fatou gives integrability of the
uncut density on the punctured sublevel before either dominated limit.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {V : Measure X} {ρ G : X → ℝ} {m B t₀ : ℝ}

/-- The endpoint estimate for annular integrands `F k` bounds both energy and
mass on the punctured sublevel. No finiteness of the ambient measure is required. -/
theorem finite_mass_of_wulff_endpoint
    (hρ : Measurable ρ) (hG : Measurable G) (hm : 0 < m)
    (hlo : ∀ x ∈ ρ ⁻¹' Ioo 0 t₀, m ≤ G x) {F : ℕ → X → ℝ}
    (hint : ∀ k, Integrable (F k) V) (hnn : ∀ k, 0 ≤ᵐ[V] F k)
    (hB : ∀ k, (∫ x, F k x ∂V) ≤ B)
    (heq : ∀ x ∈ ρ ⁻¹' Ioo 0 t₀, ∀ᶠ k in atTop, F k x = G x) :
    IntegrableOn G (ρ ⁻¹' Ioo 0 t₀) V ∧
      V (ρ ⁻¹' Ioo 0 t₀) ≤ ENNReal.ofReal B / ENNReal.ofReal m ∧
      V (ρ ⁻¹' Ioo 0 t₀) < ∞ := by
  let S := ρ ⁻¹' Ioo 0 t₀
  have hs : MeasurableSet S := measurableSet_Ioo.preimage hρ
  let f := fun k x => ENNReal.ofReal (F k x)
  have hfatou : (∫⁻ x in S, ENNReal.ofReal (G x) ∂V) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ x in S, liminf (fun k => f k x) atTop ∂V := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hs] with x hx
        have h : Tendsto (fun k => f k x) atTop (𝓝 (ENNReal.ofReal (G x))) := by
          apply tendsto_const_nhds.congr'
          filter_upwards [heq x hx] with k hk
          exact congrArg ENNReal.ofReal hk.symm
        exact h.liminf_eq.ge
      _ ≤ ∫⁻ x, liminf (fun k => f k x) atTop ∂V := setLIntegral_le_lintegral _ _
      _ ≤ liminf (fun k => ∫⁻ x, f k x ∂V) atTop :=
        lintegral_liminf_le' fun k => (hint k).aemeasurable.ennreal_ofReal
      _ ≤ _ := by
        refine liminf_le_of_frequently_le' (.of_forall fun k => ?_)
        exact (ofReal_integral_eq_lintegral_ofReal (hint k) (hnn k)).symm.le.trans
          (ENNReal.ofReal_le_ofReal (hB k))
  have hpos : 0 ≤ᵐ[V.restrict S] G :=
    (ae_restrict_mem hs).mono fun x hx => hm.le.trans (hlo x hx)
  have hm' := ENNReal.ofReal_ne_zero_iff.mpr hm
  have hmass : V S ≤ ENNReal.ofReal B / ENNReal.ofReal m := by
    apply (ENNReal.le_div_iff_mul_le (.inl hm') (.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm, ← setLIntegral_const]
    apply le_trans _ hfatou
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ENNReal.ofReal_le_ofReal (hlo x hx)
  exact ⟨⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hpos).mpr
    (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩, hmass,
    hmass.trans_lt (ENNReal.div_lt_top ENNReal.ofReal_ne_top hm')⟩

private theorem cutoff_mul_le {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    ‖a * b‖ ≤ b := by
  rw [Real.norm_of_nonneg (mul_nonneg ha.1 hb)]
  exact mul_le_of_le_one_left hb ha.2

/-- At the endpoint `2 * t₀`, use the first outer cutoff. For each smaller
radius, remove the inner cutoff and then take the sharp outer limit. These
are the two limits used by `monotoneOn_wulff_of_cutoff_limits` in `Wulff`. -/
theorem wulff_cutoff_limits_of_endpoint
    (hρ : Measurable ρ) (hG : Measurable G) (ht₀ : 0 < t₀) (hm : 0 < m)
    (hlo : ∀ x ∈ ρ ⁻¹' Ioo 0 (2 * t₀), m ≤ G x)
    {η χ : ℕ → ℝ → ℝ}
    (hη : ∀ k, Measurable (η k)) (hχ : ∀ j, Measurable (χ j))
    (hηb : ∀ k r, η k r ∈ Icc (0 : ℝ) 1) (hχb : ∀ j s, χ j s ∈ Icc (0 : ℝ) 1)
    (hη₀ : ∀ k r, r ≤ 0 → η k r = 0) (hχ₀ : ∀ j s, 1 ≤ s → χ j s = 0)
    (hη₁ : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, η k r = 1)
    (hχ₁ : ∀ s ∈ Icc (0 : ℝ) (1 / 2), χ 0 s = 1)
    (hχlim : ∀ s ∈ Ioo (0 : ℝ) 1, Tendsto (fun j => χ j s) atTop (𝓝 1))
    (hint : ∀ k, Integrable (fun x => η k (ρ x) * χ 0 (ρ x / (2 * t₀)) * G x) V)
    (hB : ∀ k, (∫ x, η k (ρ x) * χ 0 (ρ x / (2 * t₀)) * G x ∂V) ≤ B) :
    IntegrableOn G (ρ ⁻¹' Ioo 0 t₀) V ∧
    V (ρ ⁻¹' Ioo 0 t₀) ≤ ENNReal.ofReal B / ENNReal.ofReal m ∧
    V (ρ ⁻¹' Ioo 0 t₀) < ∞ ∧
    (∀ j t, t ∈ Ioo 0 t₀ →
      Tendsto (fun k => ∫ x, η k (ρ x) * χ j (ρ x / t) * G x ∂V) atTop
        (𝓝 (∫ x in ρ ⁻¹' Ioo 0 t, χ j (ρ x / t) * G x ∂V))) ∧
    (∀ t, t ∈ Ioo 0 t₀ →
      Tendsto (fun j => ∫ x in ρ ⁻¹' Ioo 0 t, χ j (ρ x / t) * G x ∂V) atTop
        (𝓝 (∫ x in ρ ⁻¹' Ioo 0 t, G x ∂V))) := by
  have ht₂ : t₀ < 2 * t₀ := by rw [two_mul]; exact lt_add_of_pos_right _ ht₀
  have ht₂' := ht₀.trans ht₂
  have hsub {t : ℝ} (ht : t ≤ t₀) : ρ ⁻¹' Ioo 0 t ⊆ ρ ⁻¹' Ioo 0 t₀ :=
    fun _ hx => ⟨hx.1, hx.2.trans_le ht⟩
  have hlow : ∀ x ∈ ρ ⁻¹' Ioo 0 t₀, m ≤ G x :=
    fun x hx => hlo x ⟨hx.1, hx.2.trans ht₂⟩
  have hvanish (j k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) (hx : x ∉ ρ ⁻¹' Ioo 0 t) :
      η k (ρ x) * χ j (ρ x / t) * G x = 0 := by
    rcases le_or_gt (ρ x) 0 with h | h
    · rw [hη₀ k _ h, zero_mul, zero_mul]
    · have h' : t ≤ ρ x := le_of_not_gt fun h' => hx ⟨h, h'⟩
      rw [hχ₀ j _ ((one_le_div ht).mpr h'), mul_zero, zero_mul]
  obtain ⟨hfin, hbound, hmass⟩ := finite_mass_of_wulff_endpoint hρ hG hm hlow hint
    (fun k => ae_of_all V fun x => by
      change 0 ≤ η k (ρ x) * χ 0 (ρ x / (2 * t₀)) * G x
      by_cases hx : x ∈ ρ ⁻¹' Ioo 0 (2 * t₀)
      · exact mul_nonneg (mul_nonneg (hηb k _).1 (hχb 0 _).1) (hm.le.trans (hlo x hx))
      · exact (hvanish 0 k ht₂' x hx).ge)
    hB (fun x hx => by
      have hh : ρ x / (2 * t₀) ∈ Icc (0 : ℝ) (1 / 2) := by
        refine ⟨(div_pos hx.1 ht₂').le, (div_le_iff₀ ht₂').mpr ?_⟩
        rw [← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), one_mul]
        exact hx.2.le
      filter_upwards [hη₁ _ hx.1] with k hk
      rw [hk, hχ₁ _ hh, one_mul, one_mul])
  have hs (t : ℝ) : MeasurableSet (ρ ⁻¹' Ioo 0 t) := measurableSet_Ioo.preimage hρ
  have hweight (j : ℕ) (t : ℝ) : Measurable fun x => χ j (ρ x / t) :=
    (hχ j).comp (hρ.div_const t)
  refine ⟨hfin, hbound, hmass, ?_, ?_⟩
  · intro j t ht
    have hEq : (fun k => ∫ x in ρ ⁻¹' Ioo 0 t, η k (ρ x) * χ j (ρ x / t) * G x ∂V) =
        (fun k => ∫ x, η k (ρ x) * χ j (ρ x / t) * G x ∂V) :=
      funext fun k => setIntegral_eq_integral_of_forall_compl_eq_zero (hvanish j k ht.1)
    rw [← hEq]
    refine tendsto_integral_of_dominated_convergence G
      (fun k => (((hη k).comp hρ).mul (hweight j t) |>.mul hG).aestronglyMeasurable)
      (hfin.mono_set (hsub ht.2.le)) ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem (hs t)] with x hx
      have ha := hηb k (ρ x)
      have hb := hχb j (ρ x / t)
      exact cutoff_mul_le ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩
        (hm.le.trans (hlow x (hsub ht.2.le hx)))
    · filter_upwards [ae_restrict_mem (hs t)] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hη₁ _ hx.1] with k hk
      rw [hk, one_mul]
  · intro t ht
    refine tendsto_integral_of_dominated_convergence G
      (fun j => ((hweight j t).mul hG).aestronglyMeasurable)
      (hfin.mono_set (hsub ht.2.le)) ?_ ?_
    · intro j
      filter_upwards [ae_restrict_mem (hs t)] with x hx
      exact cutoff_mul_le (hχb j _) (hm.le.trans (hlow x (hsub ht.2.le hx)))
    · filter_upwards [ae_restrict_mem (hs t)] with x hx
      have hh : ρ x / t ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos hx.1 ht.1, (div_lt_one ht.1).mpr hx.2⟩
      simpa only [one_mul] using (hχlim _ hh).mul_const (G x)

/-- The measure-theoretic implication at §3. The test-field calculation
must supply the differential inequality and the annular bound on the derivative.
The argument establishes finite mass before passing to the two limits. -/
theorem wulff_mass_and_monotonicity_of_differential_inequality
    {σ C δ K : ℝ} (hσ : 1 < σ) (hδ : δ < 2) (hC : 0 ≤ C)
    (hσC : (2 - δ) * σ ≤ 2 - 2 * C * t₀)
    (hρ : Measurable ρ) (hG : Measurable G) (ht₀ : 0 < t₀) (hm : 0 < m)
    (hlo : ∀ x ∈ ρ ⁻¹' Ioo 0 (2 * t₀), m ≤ G x)
    {η χ : ℕ → ℝ → ℝ}
    (hη : ∀ k, Measurable (η k)) (hχ : ∀ j, Measurable (χ j))
    (hηb : ∀ k r, η k r ∈ Icc (0 : ℝ) 1) (hχb : ∀ j s, χ j s ∈ Icc (0 : ℝ) 1)
    (hη₀ : ∀ k r, r ≤ 0 → η k r = 0) (hχ₀ : ∀ j s, 1 ≤ s → χ j s = 0)
    (hη₁ : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, η k r = 1)
    (hχ₁ : ∀ s ∈ Icc (0 : ℝ) (1 / 2), χ 0 s = 1)
    (hχlim : ∀ s ∈ Ioo (0 : ℝ) 1, Tendsto (fun j => χ j s) atTop (𝓝 1))
    (hint : ∀ j k t, t ∈ Ioc 0 (2 * t₀) →
      Integrable (fun x => η k (ρ x) * χ j (ρ x / t) * G x) V)
    {D : ℕ → ℕ → ℝ → ℝ}
    (hd : ∀ j k t, t ∈ Ioc 0 (2 * t₀) →
      HasDerivAt (fun s => ∫ x, η k (ρ x) * χ j (ρ x / s) * G x ∂V) (D j k t) t)
    (hineq : ∀ j k t, t ∈ Ioc 0 (2 * t₀) →
      (2 - C * t) * (∫ x, η k (ρ x) * χ j (ρ x / t) * G x ∂V) ≤
        (2 - δ) * t * D j k t)
    (hann : ∀ k, 2 * t₀ * D 0 k (2 * t₀) ≤ K) :
    IntegrableOn G (ρ ⁻¹' Ioo 0 t₀) V ∧ V (ρ ⁻¹' Ioo 0 t₀) < ∞ ∧
    MonotoneOn (fun t => t ^ (-σ) * ∫ x in ρ ⁻¹' Ioo 0 t, G x ∂V) (Ioo 0 t₀) := by
  let M := fun (j k : ℕ) (t : ℝ) => ∫ x, η k (ρ x) * χ j (ρ x / t) * G x ∂V
  have hn : ∀ j k t, t ∈ Ioc 0 (2 * t₀) → 0 ≤ M j k t := by
    intro j k t ht
    apply integral_nonneg
    intro x
    change 0 ≤ η k (ρ x) * χ j (ρ x / t) * G x
    rcases le_or_gt (ρ x) 0 with hz | hz
    · rw [hη₀ k _ hz, zero_mul, zero_mul]
    rcases lt_or_ge (ρ x) t with hx | hx
    · exact mul_nonneg (mul_nonneg (hηb k _).1 (hχb j _).1)
        (hm.le.trans (hlo x ⟨hz, hx.trans_le ht.2⟩))
    · rw [hχ₀ j _ ((one_le_div ht.1).mpr hx), mul_zero, zero_mul]
  have hb (k : ℕ) : M 0 k (2 * t₀) ≤ K / σ :=
    truncated_wulff_endpoint_le ht₀ hσ hδ hσC (hn 0 k) (hineq 0 k) (hann k)
  have he : 2 * t₀ ∈ Ioc 0 (2 * t₀) := ⟨mul_pos two_pos ht₀, le_rfl⟩
  obtain ⟨hi, _, hf, hinner, houter⟩ :=
    wulff_cutoff_limits_of_endpoint hρ hG ht₀ hm hlo hη hχ hηb hχb hη₀ hχ₀ hη₁
      hχ₁ hχlim (fun k => hint 0 k _ he) hb
  exact ⟨hi, hf, monotoneOn_wulff_of_cutoff_limits hδ hC hσC hn hd hineq hinner houter⟩

/-- §3. Compare the energy with that at a fixed larger radius R,
then bound the mass of any set contained in the smaller Wulff sublevel.
For an ordinary punctured ball the required inclusion follows from gauge comparison. -/
theorem mass_le_rpow_of_wulff_monotonicity
    {σ R t : ℝ} (hρ : Measurable ρ) (hm : 0 < m)
    (hlo : ∀ x ∈ ρ ⁻¹' Ioo 0 t₀, m ≤ G x)
    (hi : IntegrableOn G (ρ ⁻¹' Ioo 0 t₀) V) (hf : V (ρ ⁻¹' Ioo 0 t₀) < ∞)
    (hmono : MonotoneOn (fun s => s ^ (-σ) * ∫ x in ρ ⁻¹' Ioo 0 s, G x ∂V) (Ioo 0 t₀))
    (ht : 0 < t) (htR : t ≤ R) (hR : R < t₀) {A : Set X} (ha : A ⊆ ρ ⁻¹' Ioo 0 t) :
    V A < ∞ ∧ V.real A ≤
      (R ^ (-σ) * (∫ x in ρ ⁻¹' Ioo 0 R, G x ∂V) / m) * t ^ σ := by
  have ht₀ := htR.trans_lt hR
  have hsub : ρ ⁻¹' Ioo 0 t ⊆ ρ ⁻¹' Ioo 0 t₀ := fun _ hx => ⟨hx.1, hx.2.trans ht₀⟩
  have hft := (measure_mono hsub).trans_lt hf
  have hc : IntegrableOn (fun _ => m) (ρ ⁻¹' Ioo 0 t) V := integrableOn_const hft.ne
  have hlow := setIntegral_mono_on hc (hi.mono_set hsub) (measurableSet_Ioo.preimage hρ)
    (fun x hx => hlo x (hsub hx))
  rw [setIntegral_const, smul_eq_mul] at hlow
  have he := hmono ⟨ht, ht₀⟩ ⟨ht.trans_le htR, hR⟩ htR
  dsimp only at he
  rw [Real.rpow_neg ht.le, ← div_eq_inv_mul] at he
  refine ⟨(measure_mono ha).trans_lt hft, (measureReal_mono ha hft.ne).trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hm).mpr
    (hlow.trans ((div_le_iff₀ (Real.rpow_pos_of_pos ht σ)).mp he))

end RemovableSingularityLean.RemovalCriteria
