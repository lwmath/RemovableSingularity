/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.Cutoffs
public import RemovableSingularityLean.RemovalCriteria.MovingField
public import RemovableSingularityLean.RemovalCriteria.Power
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing stationarity with the moving Wulff field

§3. The test is supported in a compact Wulff annulus.
The inner cutoff has the favorable sign. The outer cutoff supplies the
integral that differentiates the truncated mass in `Power`. The last theorem
combines the estimate with explicit smooth cutoffs and the limiting argument.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Set Topology Metric
open scoped ENNReal RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {l U : ℝ}

-- These are exactly the constants of wulffField_bounds with R = 1 and B = U.
local notation "cW" => min ((l / 2) ^ 2 / 2) (l / 2 / U)
local notation "DW" => U + U * U * ((1 + U / l) / l) + l⁻¹ * U * U
local notation "CW" => (U ^ 2 + (3 * U + U) * DW) / l
local notation "δW" => cW / 2
local notation "rW" => min (1 / U) (cW / 4 * l / (U * U))

section Test

variable {Z : Type*} [MeasurableSpace Z] {V : Measure Z} {P ν : Z → E}
  {G : E → E → ℝ} {η χ : ℝ → ℝ} {t ε : ℝ}

/-- The test vector field of §3. -/
@[expose] noncomputable def wulffTestField (G : E → E → ℝ) (η χ : ℝ → ℝ)
    (t : ℝ) : E → E :=
  ((fun r => η r * χ (r / t)) ∘ wulffGauge (G 0)) • wulffField G

private theorem cutoff_terms_zero (ht : 0 < t)
    (hη₀ : ∀ r ≤ ε, η r = 0) (hχ₀ : ∀ s, 1 ≤ s → χ s = 0)
    {r : ℝ} (hr : r ∉ Icc ε t) :
    η r * χ (r / t) = 0 ∧ η r * (-deriv χ (r / t)) * (r / t) = 0 := by
  rcases le_or_gt r ε with h | h
  · rw [hη₀ _ h, zero_mul, zero_mul, zero_mul]
    exact ⟨rfl, rfl⟩
  have htr := lt_of_not_ge fun h' => hr ⟨h.le, h'⟩
  have hs : 1 < r / t := (one_lt_div ht).mpr htr
  have heq : χ =ᶠ[𝓝 (r / t)] fun _ => 0 :=
    (eventually_gt_nhds hs).mono fun u hu => hχ₀ u hu.le
  rw [hχ₀ _ hs.le, heq.deriv_eq, deriv_const, neg_zero, mul_zero, zero_mul]
  exact ⟨rfl, rfl⟩

private theorem wulffTestField_support (ht : 0 < t)
    (hρ : Continuous (wulffGauge (G 0)))
    (hη₀ : ∀ r ≤ ε, η r = 0) (hχ₀ : ∀ s, 1 ≤ s → χ s = 0) :
    tsupport (wulffTestField G η χ t) ⊆ wulffGauge (G 0) ⁻¹' Icc ε t := by
  refine closure_minimal ?_ (isClosed_Icc.preimage hρ)
  intro x hx
  by_contra hn
  apply hx
  change (η (wulffGauge (G 0) x) * χ (wulffGauge (G 0) x / t)) • wulffField G x = 0
  rw [(cutoff_terms_zero ht hη₀ hχ₀ hn).1, zero_smul]

private theorem density_zero_outside {X : E → E} {x : E}
    (hx : x ∉ tsupport X) (n : E) : firstVariationDensity G X x n = 0 := by
  have h : X =ᶠ[𝓝 x] fun _ => (0 : E) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [firstVariationDensity_eq_contraction, h.eq_of_nhds, h.fderiv_eq, map_zero,
    fderiv_const_apply]
  simp only [anisotropicContraction, zero_apply, inner_zero_right, Finset.sum_const_zero,
    mul_zero, sub_zero, add_zero]

private theorem radial_weight_deriv (hη : ContDiff ℝ 1 η) (hχ : ContDiff ℝ 1 χ)
    (r t : ℝ) : HasDerivAt (fun u => η u * χ (u / t))
      (deriv η r * χ (r / t) + η r * (deriv χ (r / t) * (1 / t))) r :=
  (hη.differentiable one_ne_zero r).hasDerivAt.fun_mul
    ((hχ.differentiable one_ne_zero (r / t)).hasDerivAt.comp r
      ((hasDerivAt_id' r).div_const t))

/-- The nonnegative η' contribution can be dropped, and the negative χ'
contribution uses the upper contraction bound. -/
private theorem radial_weight_inequality {r C δ g M T a b a' b' : ℝ}
    (ht : 0 < t) (hrt : r ≤ t) (hC : 0 ≤ C) (hg : 0 ≤ g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : b' ≤ 0)
    (hT : 0 ≤ T) (hT' : T ≤ (2 - δ) * r * g) (hM : (2 - C * r) * g ≤ M) :
    (2 - C * t) * (a * b * g) ≤
      a * b * M + (a' * b + a * (b' * (1 / t))) * T +
        (2 - δ) * (a * (-b') * (r / t) * g) := by
  have hm := (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hrt hC) 2) hg).trans hM
  have hinner := mul_nonneg (mul_nonneg ha' hb) hT
  have houter := mul_nonneg (div_nonneg (mul_nonneg ha (neg_nonneg.mpr hb')) ht.le)
    (sub_nonneg.mpr hT')
  calc
    _ = a * b * ((2 - C * t) * g) := by ring
    _ ≤ a * b * M := mul_le_mul_of_nonneg_left hm (mul_nonneg ha hb)
    _ ≤ a * b * M + a' * b * T + a * (-b') / t * ((2 - δ) * r * g - T) :=
      (le_add_of_nonneg_right hinner).trans (le_add_of_nonneg_right houter)
    _ = _ := by ring

/-- Only compact annular integrability is used before the power estimate. -/
private theorem integrable_radial_term {ρ g : Z → ℝ} {f : ℝ → ℝ}
    (hρ : Measurable ρ) (hg : Measurable g) (hf : Continuous f)
    (hf₀ : ∀ r ∉ Icc ε t, f r = 0)
    (hA : V (ρ ⁻¹' Icc ε t) < ∞) (hb : ∀ z ∈ ρ ⁻¹' Icc ε t, ‖g z‖ ≤ U) :
    Integrable (fun z => f (ρ z) * g z) V := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := ε) (b := t)).exists_bound_of_continuousOn hf.continuousOn
  have hmeas := ((hf.measurable.comp hρ).mul hg).aestronglyMeasurable (μ := V)
  refine (IntegrableOn.of_bound hA hmeas.restrict (K * U) ?_).integrable_of_forall_notMem_eq_zero ?_
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.preimage hρ)] with z hz
    change ‖f (ρ z) * g z‖ ≤ K * U
    rw [norm_mul]
    exact mul_le_mul (hK _ hz) (hb z hz) (norm_nonneg _) ((norm_nonneg _).trans (hK _ hz))
  · intro z hz
    change f (ρ z) * g z = 0
    rw [hf₀ _ hz, zero_mul]

variable (hl : 0 < l)
  (hh : ∀ y ∈ ball (0 : E) 1, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
  (hc : ∀ y ∈ ball (0 : E) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z))
  (hb : ∀ y ∈ ball (0 : E) 1, ∀ z, ‖z‖ = 1 → l ≤ G y z ∧ G y z ≤ U)
  (htan : ∀ y ∈ ball (0 : E) 1, ∀ z, ‖z‖ = 1 → ∀ v : E, ⟪z, v⟫ = 0 →
    l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v)
  (hreg : ∀ y ∈ ball (0 : E) 1, ∀ z, ‖z‖ = 1 →
    ‖fderiv ℝ (fun p => G p z) y‖ ≤ U ∧ ‖fderiv ℝ (G y) z‖ ≤ U ∧
    ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ U ∧
    ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ U)

include hc in
private theorem frozen_smooth (z : E) (hz : z ≠ 0) : ContDiffAt ℝ 3 (G 0) z := by
  have hp : ContDiffAt ℝ 3 (fun w : E => ((0 : E), w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (hc _ (mem_ball_self zero_lt_one) z hz).comp z hp

include hc in
private theorem frozen_two (z : E) (hz : z ≠ 0) : ContDiffAt ℝ 2 (G 0) z :=
  (frozen_smooth hc z hz).of_le (by norm_num)

include hl hb in
private theorem local_upper_pos : 0 < U := by
  have h := hb _ (mem_ball_self zero_lt_one) _ ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0)
  exact hl.trans_le (h.1.trans h.2)

include hl hh hc hb htan

/-- The annular test field is globally C¹ and compactly supported in the punctured chart. -/
theorem wulffTestField_admissible (ht : 0 < t) (htU : t * U < 1) (hε : 0 < ε)
    (hη : ContDiff ℝ 1 η) (hχ : ContDiff ℝ 1 χ)
    (hη₀ : ∀ r ≤ ε, η r = 0) (hχ₀ : ∀ s, 1 ≤ s → χ s = 0) :
    ContDiff ℝ 1 (wulffTestField G η χ t) ∧ HasCompactSupport (wulffTestField G η χ t) ∧
      tsupport (wulffTestField G η χ t) ⊆ ball 0 1 \ {0} := by
  have h₀ : (0 : E) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hρ := continuous_wulffGauge hl (frozen_two hc) (hb _ h₀)
  have hs := wulffTestField_support ht hρ hη₀ hχ₀
  have hsub : tsupport (wulffTestField G η χ t) ⊆ ball 0 1 \ {0} := by
    intro x hx
    have hg := wulffGauge_comparable hl (frozen_two hc) (hb _ h₀) x
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      exact ((div_le_iff₀ (local_upper_pos hl hb)).mp (hg.1.trans (hs hx).2)).trans_lt htU
    · rintro rfl
      have hpos := hε.trans_le ((hs hx).1.trans hg.2)
      rw [norm_zero, zero_div] at hpos
      exact hpos.false
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) ((hsub.trans sdiff_subset).trans ball_subset_closedBall), hsub⟩
  by_cases hx : x ∈ tsupport (wulffTestField G η χ t)
  · obtain ⟨hball, hne⟩ := hsub hx
    have gh := (contDiffAt_wulffGauge_direction hl (hh _ h₀) (frozen_smooth hc)
      (hb _ h₀) (htan _ h₀) (show x ≠ 0 from hne)).1
    have hY := contDiffAt_wulffField zero_lt_one hl hh hc hb htan hball hne
    have hr : ContDiff ℝ 1 (fun r => η r * χ (r / t)) :=
      hη.mul (hχ.comp (contDiff_id.div_const t))
    exact (hr.contDiffAt.comp x (gh.of_le (by norm_num))).smul (hY.of_le (by norm_num))
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

include hreg

private theorem wulffTestField_density_le (ht : 0 < t) (hsmall : t < rW) (hε : 0 < ε)
    (hη : ContDiff ℝ 1 η) (hχ : ContDiff ℝ 1 χ)
    (hη₀ : ∀ r ≤ ε, η r = 0) (hχ₀ : ∀ s, 1 ≤ s → χ s = 0)
    (hηmono : Monotone η) (hχanti : Antitone χ) (x n : E) (hn : ‖n‖ = 1) :
    let r := wulffGauge (G 0) x
    (2 - CW * t) * (η r * χ (r / t) * G x n) ≤
      firstVariationDensity G (wulffTestField G η χ t) x n +
        (2 - δW) * (η r * (-deriv χ (r / t)) * (r / t) * G x n) := by
  intro r
  by_cases hr : r ∈ Icc ε t
  · obtain ⟨hC, _, _, _, hpoint⟩ :=
      wulffField_bounds zero_lt_one hl (local_upper_pos hl hb) hh hc hb htan hreg
    obtain ⟨hball, hne, hX⟩ := hpoint x (hε.trans_le hr.1) (hr.2.trans_lt hsmall)
    obtain ⟨hT, hT', hM⟩ := hX n hn
    have hηpos : 0 ≤ η r := (hη₀ ε le_rfl).ge.trans (hηmono hr.1)
    have hχpos : 0 ≤ χ (r / t) := (hχ₀ 1 le_rfl).ge.trans (hχanti ((div_le_one ht).mpr hr.2))
    rw [wulffTestField, firstVariationDensity_radial_wulffField zero_lt_one hl hh hc hb htan
      hball hne (radial_weight_deriv hη hχ _ t) n]
    exact radial_weight_inequality ht hr.2 hC (hl.le.trans (hb _ hball _ hn).1)
      hηpos hχpos hηmono.deriv_nonneg hχanti.deriv_nonpos hT hT' hM
  · have hρ := continuous_wulffGauge hl (frozen_two hc) (hb _ (mem_ball_self zero_lt_one))
    have hns : x ∉ tsupport (wulffTestField G η χ t) :=
      fun h => hr (wulffTestField_support ht hρ hη₀ hχ₀ h)
    obtain ⟨hz, hz'⟩ := cutoff_terms_zero ht hη₀ hχ₀ hr
    rw [density_zero_outside hns n, hz, hz', zero_mul, mul_zero, mul_zero, zero_add]

variable (hP : Measurable P) (hn : ∀ z, ‖ν z‖ = 1)
  (hg : Measurable (fun z => G (P z) (ν z)))
  (hloc : ∀ A : Set E, IsCompact A → A ⊆ ball 0 1 \ {0} → V (P ⁻¹' A) < ∞)
  (hstat : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X →
    tsupport X ⊆ ball 0 1 \ {0} →
    Integrable (fun z => firstVariationDensity G X (P z) (ν z)) V ∧
      (∫ z, firstVariationDensity G X (P z) (ν z) ∂V) = 0)

include hP hn hg hloc hstat

/-- §3. The right integral is t times the derivative of the truncated mass.
The estimate holds for every admissible pair of cutoffs on the indicated scale. -/
theorem wulff_test_inequality (ht : 0 < t) (hsmall : t < rW) (hε : 0 < ε)
    (hη : ContDiff ℝ 1 η) (hχ : ContDiff ℝ 1 χ)
    (hη₀ : ∀ r ≤ ε, η r = 0) (hχ₀ : ∀ s, 1 ≤ s → χ s = 0)
    (hηmono : Monotone η) (hχanti : Antitone χ) :
    let ρ := wulffGauge (G 0) ∘ P
    let g := fun z => G (P z) (ν z)
    (2 - CW * t) * (∫ z, η (ρ z) * χ (ρ z / t) * g z ∂V) ≤
      (2 - δW) * ∫ z, η (ρ z) * (-deriv χ (ρ z / t)) * (ρ z / t) * g z ∂V := by
  intro ρ g
  have hU := local_upper_pos hl hb
  have htU := (lt_div_iff₀ hU).mp (hsmall.trans_le (min_le_left _ _))
  obtain ⟨hX, hk, hs⟩ :=
    wulffTestField_admissible hl hh hc hb htan ht htU hε hη hχ hη₀ hχ₀
  obtain ⟨hiX, hzX⟩ := hstat _ hX hk hs
  have hb₀ := hb _ (mem_ball_self zero_lt_one)
  have hρ : Measurable ρ := (continuous_wulffGauge hl (frozen_two hc) hb₀).measurable.comp hP
  have hA := wulff_annulus_lt_top hl (frozen_two hc) hb₀ hloc hε htU
  have hgb (z) (hz : z ∈ ρ ⁻¹' Icc ε t) : ‖g z‖ ≤ U := by
    have hball : P z ∈ ball 0 1 := by
      rw [mem_ball, dist_zero_right]
      exact ((div_le_iff₀ hU).mp
        ((wulffGauge_comparable hl (frozen_two hc) hb₀ (P z)).1.trans hz.2)).trans_lt htU
    have hgz : l ≤ g z ∧ g z ≤ U := hb _ hball _ (hn z)
    rw [Real.norm_of_nonneg (hl.le.trans hgz.1)]
    exact hgz.2
  have hf : Continuous (fun r => η r * χ (r / t)) :=
    hη.continuous.mul (hχ.continuous.comp (continuous_id.div_const t))
  have hf' : Continuous (fun r => η r * (-deriv χ (r / t)) * (r / t)) :=
    (hη.continuous.mul (hχ.continuous_deriv_one.comp
      (continuous_id.div_const t)).neg).mul (continuous_id.div_const t)
  have hi := integrable_radial_term hρ hg hf
    (fun _ hr => (cutoff_terms_zero ht hη₀ hχ₀ hr).1) hA hgb
  have hi' := integrable_radial_term hρ hg hf'
    (fun _ hr => (cutoff_terms_zero ht hη₀ hχ₀ hr).2) hA hgb
  have hiδ := hi'.const_mul (2 - δW)
  have hI := integral_mono (hi.const_mul (2 - CW * t)) (hiX.add hiδ)
    (fun z => wulffTestField_density_le hl hh hc hb htan hreg ht hsmall hε
      hη hχ hη₀ hχ₀ hηmono hχanti (P z) (ν z) (hn z))
  rw [integral_const_mul, integral_add' hiX hiδ, hzX, zero_add, integral_const_mul] at hI
  exact hI

end Test

universe u

/-- Unit-normal formulation of §3. The exponent and working radius depend
only on the two integrand bounds. Position and unit normal parametrize the measure
on unoriented planes. The hypothesis on the mass at zero expresses extension by
zero from the punctured chart. The growth constant uses a single compact annulus. -/
theorem wulff_power_and_stationarity_of_unit_normals (hl : 0 < l) (hlu : l ≤ U) :
    ∃ σ t₀ : ℝ, 1 < σ ∧ σ < 2 ∧ 0 < t₀ ∧ 3 * t₀ * U < 1 ∧
    ∀ {G : E → E → ℝ},
      (∀ y ∈ ball (0 : E) 1, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z) →
      (∀ y ∈ ball (0 : E) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y, z)) →
      (∀ y ∈ ball (0 : E) 1, ∀ z, ‖z‖ = 1 → l ≤ G y z ∧ G y z ≤ U) →
      (∀ y ∈ ball (0 : E) 1, ∀ z, ‖z‖ = 1 → ∀ v : E, ⟪z, v⟫ = 0 →
        l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v) →
      (∀ y ∈ ball (0 : E) 1, ∀ z, ‖z‖ = 1 →
        ‖fderiv ℝ (fun p => G p z) y‖ ≤ U ∧ ‖fderiv ℝ (G y) z‖ ≤ U ∧
        ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ U ∧
        ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ U) →
    ∀ {Z : Type u} [MeasurableSpace Z] {V : Measure Z} {P ν : Z → E},
      Measurable P → (∀ᵐ z ∂V, P z ≠ 0) → (∀ z, ‖ν z‖ = 1) →
      Measurable (fun z => G (P z) (ν z)) →
      (∀ A : Set E, IsCompact A → A ⊆ ball 0 1 \ {0} → V (P ⁻¹' A) < ∞) →
      (∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ ball 0 1 \ {0} →
        Integrable (fun z => firstVariationDensity G X (P z) (ν z)) V ∧
          (∫ z, firstVariationDensity G X (P z) (ν z) ∂V) = 0) →
      let ρ := wulffGauge (G 0) ∘ P
      let g := fun z => G (P z) (ν z)
      let K := wulffCutoffSlope 0 * U * V.real (ρ ⁻¹' Icc t₀ (2 * t₀))
      V (ρ ⁻¹' Icc t₀ (2 * t₀)) < ∞ ∧
      IntegrableOn g (ρ ⁻¹' Ioo 0 t₀) V ∧ V (ρ ⁻¹' Ioo 0 t₀) < ∞ ∧
      MonotoneOn (fun s => s ^ (-σ) * ∫ z in ρ ⁻¹' Ioo 0 s, g z ∂V) (Ioo 0 t₀) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), V (P ⁻¹' (ball 0 r \ {0})) < ∞ ∧
        V.real (P ⁻¹' (ball 0 r \ {0})) ≤ ((t₀ / 2) ^ (-σ) * (K / σ) / l / l ^ σ) * r ^ σ) ∧
      ∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y → tsupport Y ⊆ ball 0 1 →
        Integrable (fun z => firstVariationDensity G Y (P z) (ν z)) V ∧
          (∫ z, firstVariationDensity G Y (P z) (ν z) ∂V) = 0 := by
  have hU := hl.trans_le hlu
  obtain ⟨hcpos, hcone⟩ := slab_constant (half_pos hl) ((half_le_self hl.le).trans hlu)
  have hδ₂ : δW < 2 := by linarith only [hcone]
  have hC : 0 ≤ CW := by positivity
  have hR : 0 < rW := by positivity
  obtain ⟨σ, t₀, hσ, hσ₂, ht₀, hsmall, hchart, hσC⟩ :=
    exists_wulff_parameters (half_pos hcpos) hδ₂ hC hR hU
  refine ⟨σ, t₀, hσ, hσ₂, ht₀, hchart, ?_⟩
  intro G hh hc hb htan hreg Z _ V P ν hP h0 hn hg hloc hstat
  have hG (x) (hx : x ∈ ball (0 : E) 1) (n) (hn' : ‖n‖ = 1) :=
    And.intro (hb _ hx _ hn') (And.intro (hreg _ hx _ hn').1 (hreg _ hx _ hn').2.1)
  have h2 : 2 * t₀ * U < 1 :=
    (mul_le_mul_of_nonneg_right (show 2 * t₀ ≤ 3 * t₀ by linarith only [ht₀]) hU.le).trans_lt hchart
  refine ⟨wulff_annulus_lt_top hl (frozen_two hc) (hb _ (mem_ball_self zero_lt_one))
    hloc ht₀ h2, ?_⟩
  obtain ⟨hη, hχ, hηb, hχb, hη₀, hχ₀, hχ₁, hL, hη₁, hχlim, hηC, hηmono, hχanti⟩ :=
    wulffCutoffs_spec
  refine wulff_power_and_stationarity_of_test hσ hδ₂ hC hσC ht₀ hl
    hη hχ hηb hχb hη₀ hχ₀ hχ₁ hL hη₁ hχlim hP h0 hn hg hloc (frozen_two hc) hG hchart hstat ?_
  intro j k t ht
  obtain ⟨ε, hε, hηzero⟩ := hη₀ k
  exact wulff_test_inequality hl hh hc hb htan hreg hP hn hg hloc hstat
    ht.1 (ht.2.trans_lt hsmall) hε (hηC k) (hχ j) hηzero (hχ₀ j) (hηmono k) (hχanti j)

end RemovableSingularityLean.RemovalCriteria
