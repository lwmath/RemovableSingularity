/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.Gauge
public import RemovableSingularityLean.RemovalCriteria.FiniteMass
public import RemovableSingularityLean.RemovalCriteria.StationaryExtension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power growth from the Wulff test

§3. Differentiate the truncated masses under the
integral, control the fixed endpoint by the mass of one compact annulus
and compare the resulting energy bound with ordinary punctured balls.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Set Topology Metric
open scoped ENNReal RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {Z : Type*} [MeasurableSpace Z] {V : Measure Z}
  {P ν : Z → E} {ρ g : Z → ℝ} {l U t₀ t σ C δ K : ℝ}

section Comparison

variable {H : E → ℝ} (hl : 0 < l) (hc : ∀ n, n ≠ 0 → ContDiffAt ℝ 2 H n)
  (hb : ∀ n, ‖n‖ = 1 → l ≤ H n ∧ H n ≤ U)

include hl hc hb

/-- Continuity of the frozen gauge, also at zero. -/
theorem continuous_wulffGauge : Continuous (wulffGauge H) := by
  have he (x y : E) : wulffGauge H x - wulffGauge H y ≤ ‖x - y‖ / l := by
    obtain ⟨e, he, hx⟩ := (wulffGauge_max hl hc hb x).1
    rw [hx]
    refine (sub_le_sub_left ((wulffGauge_max hl hc hb y).2 e he) _).trans ?_
    rw [← sub_div, ← inner_sub_left]
    exact ((wulffGauge_max hl hc hb (x - y)).2 _ he).trans
      (wulffGauge_comparable hl hc hb _).2
  apply LipschitzWith.continuous (K := ⟨l⁻¹, inv_nonneg.mpr hl.le⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  change |wulffGauge H x - wulffGauge H y| ≤ l⁻¹ * ‖x - y‖
  rw [← div_eq_inv_mul, abs_le']
  exact ⟨he x y, by rw [neg_sub, norm_sub_rev]; exact he y x⟩

/-- Local finiteness on compact subsets of the punctured ball gives a finite
mass on every closed Wulff annulus whose outer radius lies in the chart. -/
theorem wulff_annulus_lt_top
    (hloc : ∀ K : Set E, IsCompact K → K ⊆ ball 0 1 \ {0} → V (P ⁻¹' K) < ∞)
    {a b : ℝ} (ha : 0 < a) (hb' : b * U < 1) :
    V ((wulffGauge H ∘ P) ⁻¹' Icc a b) < ∞ := by
  have hu : 0 < U := by
    obtain ⟨e, he, _⟩ := (wulffGauge_max hl hc hb 0).1
    exact hl.trans_le ((hb e he).1.trans (hb e he).2)
  have hsub : wulffGauge H ⁻¹' Icc a b ⊆ ball 0 1 \ {0} := by
    intro x hx
    have h := wulffGauge_comparable hl hc hb x
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      exact ((div_le_iff₀ hu).mp (h.1.trans hx.2)).trans_lt hb'
    · rintro rfl
      have hh := ha.trans_le (hx.1.trans h.2)
      rw [norm_zero, zero_div] at hh
      exact lt_irrefl _ hh
  exact hloc _ ((isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_wulffGauge hl hc hb))
    ((hsub.trans sdiff_subset).trans ball_subset_closedBall)) hsub

/-- Compare at R = t₀/2 using ρ(x) ≤ ‖x‖/l. The factor K/σ bounds the
energy at R and transfers unchanged to the ordinary-ball estimate. -/
theorem punctured_ball_power_of_wulff_monotonicity
    (hP : Measurable P) (ht₀ : 0 < t₀)
    (hlo : ∀ z ∈ (wulffGauge H ∘ P) ⁻¹' Ioo 0 t₀, l ≤ g z)
    (hi : IntegrableOn g ((wulffGauge H ∘ P) ⁻¹' Ioo 0 t₀) V)
    (hf : V ((wulffGauge H ∘ P) ⁻¹' Ioo 0 t₀) < ∞)
    (hmono : MonotoneOn (fun s => s ^ (-σ) *
      ∫ z in (wulffGauge H ∘ P) ⁻¹' Ioo 0 s, g z ∂V) (Ioo 0 t₀))
    (hbound : (∫ z in (wulffGauge H ∘ P) ⁻¹' Ioo 0 (t₀ / 2), g z ∂V) ≤ K / σ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), V (P ⁻¹' (ball 0 r \ {0})) < ∞ ∧
      V.real (P ⁻¹' (ball 0 r \ {0})) ≤ ((t₀ / 2) ^ (-σ) * (K / σ) / l / l ^ σ) * r ^ σ := by
  have hρ := (continuous_wulffGauge hl hc hb).measurable.comp hP
  have hR := half_pos ht₀
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds (mul_pos hR hl)).filter_mono nhdsWithin_le_nhds] with r hr hrl
  have hr' : 0 < r := hr
  have hsub : P ⁻¹' (ball 0 r \ {0}) ⊆ (wulffGauge H ∘ P) ⁻¹' Ioo 0 (r / l) := by
    intro z hz
    refine ⟨wulffGauge_pos hl hc hb hz.2, (wulffGauge_comparable hl hc hb (P z)).2.trans_lt ?_⟩
    exact div_lt_div_of_pos_right (by simpa only [mem_ball, dist_zero_right] using hz.1) hl
  obtain ⟨hf', hp⟩ := mass_le_rpow_of_wulff_monotonicity hρ hl hlo hi hf hmono
    (div_pos hr' hl) ((div_le_iff₀ hl).mpr hrl.le) (half_lt_self ht₀) hsub
  refine ⟨hf', hp.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound
      (Real.rpow_nonneg hR.le (-σ))) hl.le) (Real.rpow_nonneg (div_nonneg hr'.le hl.le) σ)).trans ?_
  rw [Real.div_rpow hr'.le hl.le]
  exact le_of_eq (by ring)

end Comparison

section Differentiation

variable {χ η : ℝ → ℝ} {L : ℝ}

private theorem cutoff_slope_support (hχ₁ : ∀ s ≤ 1 / 2, χ s = 1)
    (hχ₀ : ∀ s, 1 ≤ s → χ s = 0) {s : ℝ} (hs : s ∉ Icc (1 / 2) 1) : deriv χ s = 0 := by
  rcases lt_or_ge s (1 / 2) with h | h
  · have he : χ =ᶠ[𝓝 s] (fun _ => 1) :=
      (eventually_lt_nhds h).mono fun u hu => hχ₁ u hu.le
    rw [he.deriv_eq, deriv_const]
  · have hu : 1 < s := lt_of_not_ge fun h' => hs ⟨h, h'⟩
    have he : χ =ᶠ[𝓝 s] (fun _ => 0) :=
      (eventually_gt_nhds hu).mono fun u hu' => hχ₀ u hu'.le
    rw [he.deriv_eq, deriv_const]

private theorem wulff_slope_bound (hηb : ∀ r, η r ∈ Icc (0 : ℝ) 1)
    (hL : ∀ s, ‖deriv χ s‖ ≤ L)
    {r a : ℝ} (ha : ‖a‖ ≤ U) (hs : r ∈ Icc (1 / 2 : ℝ) 1) (u : ℝ) :
    ‖η u * (-deriv χ r) * r * a‖ ≤ L * U := by
  have he : ‖η u‖ ≤ 1 := by rw [Real.norm_of_nonneg (hηb u).1]; exact (hηb u).2
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg
    ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1)]
  refine mul_le_mul ?_ ha (norm_nonneg _) ((norm_nonneg _).trans (hL r))
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs.2).trans
    ((mul_le_of_le_one_left (norm_nonneg _) he).trans (hL r))

/-- Differentiate the truncated Wulff mass at positive t. The bound used to
differentiate is supported where t/4 ≤ ρ ≤ 3t₀, away from the puncture. -/
theorem hasDerivAt_truncated_wulff_mass
    (ht : t ∈ Ioc 0 (2 * t₀)) (hρ : Measurable ρ) (hg : Measurable g)
    (hη : Measurable η) (hηb : ∀ r, η r ∈ Icc (0 : ℝ) 1)
    (hχ : ContDiff ℝ 1 χ) (hχ₁ : ∀ s ≤ 1 / 2, χ s = 1)
    (hχ₀ : ∀ s, 1 ≤ s → χ s = 0) (hL : ∀ s, ‖deriv χ s‖ ≤ L)
    (hU : ∀ z ∈ ρ ⁻¹' Ioc 0 (3 * t₀), ‖g z‖ ≤ U)
    (hA : V (ρ ⁻¹' Icc (t / 4) (3 * t₀)) < ∞)
    (hi : Integrable (fun z => η (ρ z) * χ (ρ z / t) * g z) V) :
    HasDerivAt (fun s => ∫ z, η (ρ z) * χ (ρ z / s) * g z ∂V)
      ((∫ z, η (ρ z) * (-deriv χ (ρ z / t)) * (ρ z / t) * g z ∂V) / t) t := by
  classical
  let A := ρ ⁻¹' Icc (t / 4) (3 * t₀)
  let F' := fun s z => η (ρ z) * (-deriv χ (ρ z / s)) * (ρ z / s) * g z / s
  have hpos : 0 < t₀ := by linarith only [ht.1, ht.2]
  have hs : Ioo (t / 2) (3 * t₀) ∈ 𝓝 t :=
    Ioo_mem_nhds (half_lt_self ht.1) (by linarith only [ht.2, hpos])
  have hm : MeasurableSet A := measurableSet_Icc.preimage hρ
  rw [← integral_div]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => η (ρ z) * χ (ρ z / s) * g z) (F' := F')
    (bound := A.indicator (fun _ => L * U / (t / 2))) hs ?_ hi ?_ ?_ ?_ ?_).2
  · exact .of_forall fun s => (((hη.comp hρ).mul
      (hχ.continuous.measurable.comp (hρ.div_const s))).mul hg).aestronglyMeasurable
  · exact (((((hη.comp hρ).mul
      (hχ.continuous_deriv_one.measurable.comp (hρ.div_const t)).neg).mul
      (hρ.div_const t)).mul hg).div_const t).aestronglyMeasurable
  · refine .of_forall fun z s hst => ?_
    have hsp := (half_pos ht.1).trans hst.1
    unfold F'
    by_cases hz : ρ z / s ∈ Icc (1 / 2 : ℝ) 1
    · have hza : z ∈ A :=
        ⟨by linarith only [hst.1, (le_div_iff₀ hsp).mp hz.1],
          ((div_le_one hsp).mp hz.2).trans hst.2.le⟩
      have hzg := hU z ⟨(div_pos ht.1 (by norm_num : (0 : ℝ) < 4)).trans_le hza.1, hza.2⟩
      rw [indicator_of_mem hza, norm_div, Real.norm_of_nonneg hsp.le]
      exact div_le_div₀ (mul_nonneg ((norm_nonneg _).trans (hL 0)) ((norm_nonneg _).trans hzg))
        (wulff_slope_bound hηb hL hzg hz _) (half_pos ht.1) hst.1.le
    · rw [cutoff_slope_support hχ₁ hχ₀ hz, neg_zero, mul_zero, zero_mul, zero_mul,
        zero_div, norm_zero]
      by_cases hza : z ∈ A
      · rw [indicator_of_mem hza]
        have hzg := hU z ⟨(div_pos ht.1 (by norm_num : (0 : ℝ) < 4)).trans_le hza.1, hza.2⟩
        exact div_nonneg (mul_nonneg ((norm_nonneg _).trans (hL 0))
          ((norm_nonneg _).trans hzg)) (half_pos ht.1).le
      · rw [indicator_of_notMem hza]
  · exact (integrable_indicator_iff hm).mpr (integrableOn_const hA.ne)
  · refine .of_forall fun z s hst => ?_
    have hs0 := ((half_pos ht.1).trans hst.1).ne'
    have hratio := (hasDerivAt_const s (ρ z)).fun_div (hasDerivAt_id' s) hs0
    have hdc := ((hχ.differentiable one_ne_zero _).hasDerivAt.comp s hratio)
    apply ((hdc.const_mul (η (ρ z))).mul_const (g z)).congr_deriv
    unfold F'
    simp only [div_eq_mul_inv]
    ring

/-- At the outer endpoint the derivative only samples one fixed annulus.
This bound is uniform in the inner cutoff. -/
theorem wulff_endpoint_slope_le (ht₀ : 0 < t₀)
    (hηb : ∀ r, η r ∈ Icc (0 : ℝ) 1) (hχ₁ : ∀ s ≤ 1 / 2, χ s = 1)
    (hχ₀ : ∀ s, 1 ≤ s → χ s = 0) (hL : ∀ s, ‖deriv χ s‖ ≤ L)
    (hU : ∀ z ∈ ρ ⁻¹' Icc t₀ (2 * t₀), ‖g z‖ ≤ U)
    (hA : V (ρ ⁻¹' Icc t₀ (2 * t₀)) < ∞) :
    (∫ z, η (ρ z) * (-deriv χ (ρ z / (2 * t₀))) * (ρ z / (2 * t₀)) * g z ∂V) ≤
      L * U * V.real (ρ ⁻¹' Icc t₀ (2 * t₀)) := by
  let A := ρ ⁻¹' Icc t₀ (2 * t₀)
  have he (z) : ρ z / (2 * t₀) ∈ Icc (1 / 2 : ℝ) 1 ↔ z ∈ A := by
    have h := mul_pos two_pos ht₀
    rw [mem_Icc, le_div_iff₀ h, div_le_one h, show 1 / 2 * (2 * t₀) = t₀ by ring]
    exact Iff.rfl
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) (μ := V) (f := fun z =>
    η (ρ z) * (-deriv χ (ρ z / (2 * t₀))) * (ρ z / (2 * t₀)) * g z) ?_]
  · exact norm_setIntegral_le_of_norm_le_const hA
      (fun z hz => wulff_slope_bound hηb hL (hU z hz) ((he z).mpr hz) _)
  · intro z hz
    rw [cutoff_slope_support hχ₁ hχ₀ (mt (he z).mp hz), neg_zero, mul_zero, zero_mul, zero_mul]

end Differentiation

/-- Recover the quantitative bound on the uncut energy from the endpoint
estimate. Dominated convergence is used only after Fatou has given integrability. -/
private theorem wulff_energy_le_of_endpoint
    (hρ : Measurable ρ) (ht₀ : 0 < t₀)
    (hi : IntegrableOn g (ρ ⁻¹' Ioo 0 t₀) V)
    {F : ℕ → Z → ℝ} (hint : ∀ k, Integrable (F k) V)
    (hnn : ∀ k z, 0 ≤ F k z)
    (hle : ∀ k z, z ∈ ρ ⁻¹' Ioo 0 (t₀ / 2) → F k z ≤ g z)
    (heq : ∀ z ∈ ρ ⁻¹' Ioo 0 (t₀ / 2), ∀ᶠ k in atTop, F k z = g z)
    (hb : ∀ k, (∫ z, F k z ∂V) ≤ K) :
    (∫ z in ρ ⁻¹' Ioo 0 (t₀ / 2), g z ∂V) ≤ K := by
  let S := ρ ⁻¹' Ioo 0 (t₀ / 2)
  have hs : MeasurableSet S := measurableSet_Ioo.preimage hρ
  have hsub : S ⊆ ρ ⁻¹' Ioo 0 t₀ := fun _ hz => ⟨hz.1, hz.2.trans (half_lt_self ht₀)⟩
  have hlim : Tendsto (fun k => ∫ z in S, F k z ∂V) atTop (𝓝 (∫ z in S, g z ∂V)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun k => (hint k).aestronglyMeasurable.restrict) (hi.mono_set hsub) ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem hs] with z hz
      rw [Real.norm_of_nonneg (hnn k z)]
      exact hle k z hz
    · filter_upwards [ae_restrict_mem hs] with z hz
      exact tendsto_const_nhds.congr' ((heq z hz).mono fun _ he => he.symm)
  exact le_of_tendsto hlim (.of_forall fun k =>
    (setIntegral_le_integral (hint k) (.of_forall (hnn k))).trans (hb k))

private theorem truncated_integrable
    {η χ : ℝ → ℝ} (ht : t ∈ Ioc 0 (2 * t₀)) (hρ : Measurable ρ) (hg : Measurable g)
    (hη : Measurable η) (hχ : Measurable χ)
    (hηb : ∀ r, η r ∈ Icc (0 : ℝ) 1) (hχb : ∀ r, χ r ∈ Icc (0 : ℝ) 1)
    (hη₀ : ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ ε, η r = 0)
    (hχ₀ : ∀ s, 1 ≤ s → χ s = 0)
    (hb : ∀ z ∈ ρ ⁻¹' Ioc 0 (3 * t₀), 0 ≤ g z ∧ g z ≤ U)
    (ha : ∀ a : ℝ, 0 < a → V (ρ ⁻¹' Icc a (3 * t₀)) < ∞) :
    Integrable (fun z => η (ρ z) * χ (ρ z / t) * g z) V := by
  obtain ⟨ε, hε, hηε⟩ := hη₀
  let S := ρ ⁻¹' Icc ε (3 * t₀)
  have hs : MeasurableSet S := measurableSet_Icc.preimage hρ
  have hm := (((hη.comp hρ).mul (hχ.comp (hρ.div_const t))).mul hg).aestronglyMeasurable (μ := V)
  refine (IntegrableOn.of_bound (ha ε hε) hm.restrict U ?_).integrable_of_forall_notMem_eq_zero ?_
  · filter_upwards [ae_restrict_mem hs] with z hz
    obtain ⟨hn, hu⟩ := hb z ⟨hε.trans_le hz.1, hz.2⟩
    have hn' := mul_nonneg (hηb (ρ z)).1 (hχb (ρ z / t)).1
    change ‖η (ρ z) * χ (ρ z / t) * g z‖ ≤ U
    rw [Real.norm_of_nonneg (mul_nonneg hn' hn)]
    exact (mul_le_of_le_one_left hn ((mul_le_of_le_one_left
      (hχb _).1 (hηb _).2).trans (hχb _).2)).trans hu
  · intro z hz
    change η (ρ z) * χ (ρ z / t) * g z = 0
    rcases le_or_gt (ρ z) ε with h | h
    · rw [hηε _ h, zero_mul, zero_mul]
    have hl : 3 * t₀ < ρ z := lt_of_not_ge fun h' => hz ⟨h.le, h'⟩
    rw [hχ₀ _ ((one_le_div ht.1).mpr (by linarith only [ht.1, ht.2, hl])), mul_zero, zero_mul]

section Test

variable {η χ : ℕ → ℝ → ℝ} {L : ℕ → ℝ}
  (hσ : 1 < σ) (hδ : δ < 2) (hC : 0 ≤ C) (hσC : (2 - δ) * σ ≤ 2 - 2 * C * t₀)
  (ht₀ : 0 < t₀) (hl : 0 < l)
  (hη : ∀ k, Measurable (η k)) (hχ : ∀ j, ContDiff ℝ 1 (χ j))
  (hηb : ∀ k r, η k r ∈ Icc (0 : ℝ) 1) (hχb : ∀ j s, χ j s ∈ Icc (0 : ℝ) 1)
  (hη₀ : ∀ k, ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ ε, η k r = 0)
  (hχ₀ : ∀ j s, 1 ≤ s → χ j s = 0) (hχ₁ : ∀ j s, s ≤ 1 / 2 → χ j s = 1)
  (hL : ∀ j s, ‖deriv (χ j) s‖ ≤ L j)
  (hη₁ : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, η k r = 1)
  (hχlim : ∀ s ∈ Ioo (0 : ℝ) 1, Tendsto (fun j => χ j s) atTop (𝓝 1))

include hσ hδ hC hσC ht₀ hl hη hχ hηb hχb hη₀ hχ₀ hχ₁ hL hη₁ hχlim

/-- Starting with the geometric inequality of §3, the annular
derivative estimate, integrability, monotonicity and the energy bound at t₀/2
follow without any mass hypothesis near the puncture. -/
theorem wulff_energy_and_monotonicity_of_test
    (hρ : Measurable ρ) (hg : Measurable g)
    (hb : ∀ z ∈ ρ ⁻¹' Ioc 0 (3 * t₀), l ≤ g z ∧ g z ≤ U)
    (ha : ∀ a : ℝ, 0 < a → V (ρ ⁻¹' Icc a (3 * t₀)) < ∞)
    (htest : ∀ j k t, t ∈ Ioc 0 (2 * t₀) →
      (2 - C * t) * (∫ z, η k (ρ z) * χ j (ρ z / t) * g z ∂V) ≤
        (2 - δ) * ∫ z, η k (ρ z) * (-deriv (χ j) (ρ z / t)) * (ρ z / t) * g z ∂V) :
    IntegrableOn g (ρ ⁻¹' Ioo 0 t₀) V ∧ V (ρ ⁻¹' Ioo 0 t₀) < ∞ ∧
    MonotoneOn (fun s => s ^ (-σ) * ∫ z in ρ ⁻¹' Ioo 0 s, g z ∂V) (Ioo 0 t₀) ∧
    (∫ z in ρ ⁻¹' Ioo 0 (t₀ / 2), g z ∂V) ≤
      L 0 * U * V.real (ρ ⁻¹' Icc t₀ (2 * t₀)) / σ := by
  let T := 2 * t₀
  let K := L 0 * U * V.real (ρ ⁻¹' Icc t₀ T)
  let F := fun j k t z => η k (ρ z) * χ j (ρ z / t) * g z
  let D := fun j k t =>
    (∫ z, η k (ρ z) * (-deriv (χ j) (ρ z / t)) * (ρ z / t) * g z ∂V) / t
  have hT : T ∈ Ioc 0 T := ⟨mul_pos two_pos ht₀, le_rfl⟩
  have hT' : T ≤ 3 * t₀ := by unfold T; linarith only [ht₀]
  have hgu (z) (hz : z ∈ ρ ⁻¹' Ioc 0 (3 * t₀)) : ‖g z‖ ≤ U := by
    rw [Real.norm_of_nonneg (hl.le.trans (hb z hz).1)]
    exact (hb z hz).2
  have hχm j := (hχ j).continuous.measurable
  have hi (j k t) (ht : t ∈ Ioc 0 T) : Integrable (F j k t) V :=
    truncated_integrable ht hρ hg (hη k) (hχm j) (hηb k) (hχb j) (hη₀ k) (hχ₀ j)
      (fun z hz => ⟨hl.le.trans (hb z hz).1, (hb z hz).2⟩) ha
  have hd (j k t) (ht : t ∈ Ioc 0 T) :
      HasDerivAt (fun s => ∫ z, F j k s z ∂V) (D j k t) t :=
    hasDerivAt_truncated_wulff_mass ht hρ hg (hη k) (hηb k) (hχ j) (hχ₁ j) (hχ₀ j) (hL j)
      hgu (ha _ (div_pos ht.1 (by norm_num))) (hi j k t ht)
  have hineq (j k t) (ht : t ∈ Ioc 0 T) :
      (2 - C * t) * (∫ z, F j k t z ∂V) ≤ (2 - δ) * t * D j k t := by
    unfold D
    rw [mul_assoc, mul_div_cancel₀ _ ht.1.ne']
    exact htest j k t ht
  have hann (k) : T * D 0 k T ≤ K := by
    unfold D
    rw [mul_div_cancel₀ _ hT.1.ne']
    exact wulff_endpoint_slope_le ht₀ (hηb k) (hχ₁ 0) (hχ₀ 0) (hL 0)
      (fun z hz => hgu z ⟨ht₀.trans_le hz.1, hz.2.trans hT'⟩)
      ((measure_mono (preimage_mono (Icc_subset_Icc le_rfl hT'))).trans_lt (ha _ ht₀))
  have hzero (k r) (hr : r ≤ 0) : η k r = 0 := by
    obtain ⟨_, hε, he⟩ := hη₀ k
    exact he _ (hr.trans hε.le)
  obtain ⟨hgi, hfin, hm⟩ := wulff_mass_and_monotonicity_of_differential_inequality
    hσ hδ hC hσC hρ hg ht₀ hl (fun z hz => (hb z ⟨hz.1, hz.2.le.trans hT'⟩).1)
    hη hχm hηb hχb hzero hχ₀ hη₁ (fun s hs => hχ₁ 0 s hs.2) hχlim hi hd hineq hann
  refine ⟨hgi, hfin, hm, ?_⟩
  have hnn (k t) (ht : t ∈ Ioc 0 T) (z) : 0 ≤ F 0 k t z := by
    unfold F
    rcases le_or_gt (ρ z) 0 with hz | hz
    · rw [hzero k _ hz, zero_mul, zero_mul]
    rcases lt_or_ge (ρ z) t with hz' | hz'
    · exact mul_nonneg (mul_nonneg (hηb _ _).1 (hχb _ _).1)
        (hl.le.trans (hb z ⟨hz, hz'.le.trans (ht.2.trans hT')⟩).1)
    · rw [hχ₀ _ _ ((one_le_div ht.1).mpr hz'), mul_zero, zero_mul]
  have hone (z) (hz : z ∈ ρ ⁻¹' Ioo 0 (t₀ / 2)) : χ 0 (ρ z / T) = 1 := by
    apply hχ₁
    exact (div_le_iff₀ hT.1).mpr (by unfold T; linarith only [hz.2, ht₀])
  refine wulff_energy_le_of_endpoint (F := fun k => F 0 k T) hρ ht₀ hgi
    (fun k => hi 0 k T hT) (fun k => hnn k T hT) ?_ ?_ ?_
  · intro k z hz
    unfold F
    rw [hone z hz, mul_one]
    exact mul_le_of_le_one_left (hl.le.trans
      (hb z ⟨hz.1, by linarith only [hz.2, ht₀]⟩).1) (hηb _ _).2
  · intro z hz
    filter_upwards [hη₁ _ hz.1] with k hk
    unfold F
    rw [hk, hone z hz, one_mul, one_mul]
  · intro k
    exact truncated_wulff_endpoint_le ht₀ hσ hδ hσC
      (fun t ht => integral_nonneg (hnn k t ht)) (hineq 0 k) (hann k)

/-- §3, conditional on the geometric inequality
obtained by testing with the moving Wulff field. The power constant uses
only the derivative bound for χ₀ and the mass on t₀ ≤ ρ ≤ 2t₀, besides
the integrand bounds and the working parameters. The slightly larger
chart margin 3t₀U < 1 is used when differentiating at the outer endpoint. -/
theorem wulff_power_and_stationarity_of_test
    {G : E → E → ℝ} (hP : Measurable P) (h0 : ∀ᵐ z ∂V, P z ≠ 0)
    (hn : ∀ z, ‖ν z‖ = 1) (hg : Measurable (fun z => G (P z) (ν z)))
    (hloc : ∀ A : Set E, IsCompact A → A ⊆ ball 0 1 \ {0} → V (P ⁻¹' A) < ∞)
    (hc : ∀ n, n ≠ 0 → ContDiffAt ℝ 2 (G 0) n)
    (hG : ∀ x ∈ ball (0 : E) 1, ∀ n : E, ‖n‖ = 1 → (l ≤ G x n ∧ G x n ≤ U) ∧
      ‖fderiv ℝ (fun y => G y n) x‖ ≤ U ∧ ‖fderiv ℝ (G x) n‖ ≤ U)
    (hchart : 3 * t₀ * U < 1)
    (hstat : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X →
      tsupport X ⊆ ball 0 1 \ {0} →
      Integrable (fun z => firstVariationDensity G X (P z) (ν z)) V ∧
        (∫ z, firstVariationDensity G X (P z) (ν z) ∂V) = 0) :
    let ρ := wulffGauge (G 0) ∘ P
    let g := fun z => G (P z) (ν z)
    let K := L 0 * U * V.real (ρ ⁻¹' Icc t₀ (2 * t₀))
    (∀ j k t, t ∈ Ioc 0 (2 * t₀) →
      (2 - C * t) * (∫ z, η k (ρ z) * χ j (ρ z / t) * g z ∂V) ≤
        (2 - δ) * ∫ z, η k (ρ z) * (-deriv (χ j) (ρ z / t)) * (ρ z / t) * g z ∂V) →
    IntegrableOn g (ρ ⁻¹' Ioo 0 t₀) V ∧ V (ρ ⁻¹' Ioo 0 t₀) < ∞ ∧
    MonotoneOn (fun s => s ^ (-σ) * ∫ z in ρ ⁻¹' Ioo 0 s, g z ∂V) (Ioo 0 t₀) ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ), V (P ⁻¹' (ball 0 r \ {0})) < ∞ ∧
      V.real (P ⁻¹' (ball 0 r \ {0})) ≤ ((t₀ / 2) ^ (-σ) * (K / σ) / l / l ^ σ) * r ^ σ) ∧
    ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y → tsupport Y ⊆ ball 0 1 →
      Integrable (fun z => firstVariationDensity G Y (P z) (ν z)) V ∧
        (∫ z, firstVariationDensity G Y (P z) (ν z) ∂V) = 0 := by
  intro ρ g K htest
  have hb (n) (hn' : ‖n‖ = 1) := (hG 0 (mem_ball_self zero_lt_one) n hn').1
  have hu : 0 < U := by
    obtain ⟨e, he, _⟩ := (wulffGauge_max hl hc hb 0).1
    exact hl.trans_le ((hb e he).1.trans (hb e he).2)
  have hρ : Measurable ρ := (continuous_wulffGauge hl hc hb).measurable.comp hP
  have hgb (z) (hz : z ∈ ρ ⁻¹' Ioc 0 (3 * t₀)) : l ≤ g z ∧ g z ≤ U := by
    have hz' : P z ∈ ball 0 1 := by
      rw [mem_ball, dist_zero_right]
      exact ((div_le_iff₀ hu).mp
        ((wulffGauge_comparable hl hc hb (P z)).1.trans hz.2)).trans_lt hchart
    exact (hG _ hz' _ (hn z)).1
  obtain ⟨hi, hf, hm, he⟩ := wulff_energy_and_monotonicity_of_test
    hσ hδ hC hσC ht₀ hl hη hχ hηb hχb hη₀ hχ₀ hχ₁ hL hη₁ hχlim hρ hg hgb
    (fun _ ha => wulff_annulus_lt_top hl hc hb hloc ha hchart) htest
  have hp := punctured_ball_power_of_wulff_monotonicity hl hc hb hP ht₀
    (fun z hz => (hgb z ⟨hz.1, by linarith only [hz.2, ht₀]⟩).1) hi hf hm he
  refine ⟨hi, hf, hm, hp, fun Y hY hk hs => ?_⟩
  refine stationary_across_puncture (B := U) hP h0 (.of_forall hn) hσ hp zero_lt_one
    ?_ hstat hY hk hs
  intro x hx n hn'
  obtain ⟨⟨hlo, hhi⟩, hd⟩ := hG x hx n hn'
  exact ⟨by rw [Real.norm_of_nonneg (hl.le.trans hlo)]; exact hhi, hd⟩

end Test

end RemovableSingularityLean.RemovalCriteria
